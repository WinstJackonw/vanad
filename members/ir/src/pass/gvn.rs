//! Global value numbering and code motion.

use crate::{
    BlockArgument, BlockRef, Function, Ty, Value,
    analysis::{CfgGraph, DominatorTree, FunctionAnalysisManager, FunctionPass, PreservedAnalyses},
    ir::equivalence::OperationSignature,
};
use hashbrown::HashMap;

mod motion;
pub(super) use motion::can_move;

/// Eliminates redundant scalar computations and schedules movable instructions.
pub struct GVN;

type Number = usize;

#[derive(PartialEq, Eq, Hash)]
enum Expression<'c> {
    Number(Number),
    Operation(OperationSignature<'c>, Vec<Number>),
    BlockArgument(BlockRef<'c>, Ty<'c>, Vec<Number>),
}

struct ValueGraph<'c> {
    values: Vec<Value<'c>>,
    inputs: Vec<Vec<Number>>,
}

impl vanad_support::graph::Graph for ValueGraph<'_> {
    type Node = Number;

    fn successors(&self, node: Number) -> impl Iterator<Item = Number> + '_ {
        self.inputs[node].iter().copied()
    }
}

struct Numbering<'c> {
    ids: HashMap<Value<'c>, Number>,
    numbers: Vec<Number>,
}

const TOP: Number = usize::MAX;

impl<'c> Numbering<'c> {
    fn solve(dom: &DominatorTree<'c>, cfg: &CfgGraph<'_, 'c>) -> Self {
        let values: Vec<_> = dom
            .reverse_post_order()
            .iter()
            .flat_map(|block| {
                block
                    .arguments()
                    .map(BlockArgument::value)
                    .chain(block.operations().map(|op| op.result().value()))
            })
            .collect();
        let ids: HashMap<_, _> = values.iter().copied().zip(0..).collect();
        let mut inputs: Vec<Vec<_>> = values
            .iter()
            .map(|value| match value.def() {
                crate::ValueDef::Argument(arg) if arg.block() != dom.root() => cfg
                    .incoming_values(arg)
                    .filter(|(edge, _)| dom.is_reachable(edge.source))
                    .map(|(_, input)| ids[&input])
                    .collect(),
                crate::ValueDef::Result(result) if result.owner().is_cse_candidate() => result
                    .owner()
                    .operands()
                    .map(|operand| ids[&operand.value()])
                    .collect(),
                _ => Vec::new(),
            })
            .collect();
        // The synthetic root also reaches unused definitions.
        let root = values.len();
        inputs.push((0..root).collect());
        let graph = ValueGraph { values, inputs };
        let mut numbering = Self {
            ids,
            numbers: vec![TOP; root],
        };
        let mut global = HashMap::new();
        let mut local = HashMap::new();
        // Edges point to definitions, so sink-first order solves dependencies first.
        for component in vanad_support::graph::strongly_connected_components(&graph, root) {
            let first = component[0];
            if first == root {
                continue;
            }
            if component.len() == 1 && !graph.inputs[first].contains(&first) {
                numbering.numbers[first] = match numbering.expression(&graph, first) {
                    Expression::Number(number) => number,
                    key => *global.entry(key).or_insert(first),
                };
                continue;
            }

            numbering.solve_cycle(&graph, &component, &mut global, &mut local);
        }
        numbering
    }

    fn solve_cycle(
        &mut self,
        graph: &ValueGraph<'c>,
        component: &[Number],
        global: &mut HashMap<Expression<'c>, Number>,
        local: &mut HashMap<Expression<'c>, Number>,
    ) {
        // Rebuild tentative keys each round. A changing backedge can split
        // a class, so only publish expressions from a stable round.
        for _ in 0..=2 * component.len() {
            local.clear();
            let mut changed = false;
            for &id in component {
                let number = match self.expression(graph, id) {
                    Expression::Number(number) => number,
                    key => match global.get(&key) {
                        Some(&number) => number,
                        None => *local.entry(key).or_insert(id),
                    },
                };
                changed |= self.numbers[id] != number;
                self.numbers[id] = number;
            }
            if !changed && component.iter().all(|&id| self.numbers[id] != TOP) {
                global.extend(local.drain());
                return;
            }
        }
        // Tentative leaders can change non-monotonically. If the iteration
        // budget runs out, discard all assumptions about this component.
        for &id in component {
            self.numbers[id] = id;
        }
    }

    fn number(&self, value: Value<'c>) -> Number {
        self.numbers[self.ids[&value]]
    }

    fn expression(&self, graph: &ValueGraph<'c>, id: Number) -> Expression<'c> {
        let value = graph.values[id];
        let mut inputs: Vec<_> = graph.inputs[id].iter().map(|&i| self.numbers[i]).collect();
        if let Some(op) = value.get_defining_op() {
            if !op.is_cse_candidate() {
                return Expression::Number(id);
            }
            if op.is_commutative() && inputs.len() == 2 {
                inputs.sort_unstable();
            }
            return Expression::Operation(op.into(), inputs);
        }
        if inputs.is_empty() {
            return Expression::Number(id);
        }
        let mut known = inputs.iter().copied().filter(|&n| n != TOP);
        let Some(first) = known.next() else {
            return Expression::Number(TOP);
        };
        if known.all(|n| n == first) {
            return Expression::Number(first);
        }
        // Preserve parallel edges in their original order.
        Expression::BlockArgument(value.block(), value.ty(), inputs)
    }

    fn eliminate(&self, dom: &DominatorTree<'c>) -> PreservedAnalyses {
        let mut available = vec![None; self.numbers.len()];
        let mut path = Vec::new();
        let mut work = vec![(dom.root(), 0)];
        let mut preserved = PreservedAnalyses::All;
        while let Some((block, mark)) = work.pop() {
            // Restore the parent's scope before visiting a sibling, as in CSE.
            for number in path.drain(mark..) {
                available[number] = None;
            }
            for value in block
                .arguments()
                .map(BlockArgument::value)
                .chain(block.operations().map(|op| op.result().value()))
            {
                let number = self.number(value);
                let Some(leader) = available[number] else {
                    available[number] = Some(value);
                    path.push(number);
                    continue;
                };
                match value.get_defining_op() {
                    Some(op) if op.is_cse_candidate() => {
                        value.replace_all_uses_with(leader);
                        op.erase();
                    }
                    None if !value.use_empty() => value.replace_all_uses_with(leader),
                    _ => continue,
                }
                preserved = PreservedAnalyses::Cfg;
            }
            work.extend(dom.children(block).map(|child| (child, path.len())));
        }
        preserved
    }

    fn hoist_shared(&self, dom: &DominatorTree<'c>, motion: &motion::CodeMotion<'_, 'c>) -> bool {
        let mut by_number = HashMap::new();
        let mut groups = Vec::<Vec<_>>::new();
        for op in dom
            .reverse_post_order()
            .iter()
            .flat_map(|block| block.operations())
            .filter(|&op| motion::can_move(op))
        {
            let number = self.number(op.result().value());
            let group = *by_number.entry(number).or_insert_with(|| {
                groups.push(Vec::new());
                groups.len() - 1
            });
            groups[group].push(op);
        }

        // Rewriting each group can make its leader available to later groups.
        let mut changed = false;
        for group in groups {
            let Some((leader, block)) = motion.shared_placement(&group) else {
                continue;
            };
            leader.move_before(block, None);
            let replacement = leader.result().value();
            for op in group.into_iter().filter(|&op| op != leader) {
                op.result().value().replace_all_uses_with(replacement);
                op.erase();
            }
            changed = true;
        }
        changed
    }
}

impl FunctionPass for GVN {
    fn run_with_analyses<'c>(
        &mut self,
        f: &mut Function<'c>,
        analyses: &mut FunctionAnalysisManager<'c>,
    ) -> PreservedAnalyses {
        let cfg = analyses.cfg(f);
        let dom = analyses.dominator_tree(f);
        let numbering = Numbering::solve(dom, &cfg.graph(f));
        let mut preserved = numbering.eliminate(dom);
        let motion = motion::CodeMotion::new(dom, cfg);
        loop {
            // Scheduling can expose new dominating operands. Shared hoisting
            // eliminates at least one operation and can change users' placements.
            if !numbering.hoist_shared(dom, &motion) && !motion.schedule() {
                break;
            }
            numbering.eliminate(dom);
            preserved = PreservedAnalyses::Cfg;
        }
        preserved
    }
}

#[cfg(test)]
mod tests;
