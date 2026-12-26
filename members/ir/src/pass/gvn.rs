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
    Operation(OperationSignature<'c>, Vec<Number>),
    BlockArgument(BlockRef<'c>, Ty<'c>, Vec<Number>),
}

struct Numbering<'c> {
    ids: HashMap<Value<'c>, Number>,
    parents: Vec<Number>,
}

impl<'c> Numbering<'c> {
    fn new(blocks: &[BlockRef<'c>]) -> Self {
        let values = blocks.iter().flat_map(|block| {
            block
                .arguments()
                .map(BlockArgument::value)
                .chain(block.operations().map(|op| op.result().value()))
        });
        let ids: HashMap<_, _> = values.zip(0..).collect();
        let parents = (0..ids.len()).collect();
        Self { ids, parents }
    }

    fn number(&mut self, value: Value<'c>) -> Number {
        let mut id = self.ids[&value];
        while self.parents[id] != id {
            self.parents[id] = self.parents[self.parents[id]];
            id = self.parents[id];
        }
        id
    }

    fn merge(&mut self, value: Value<'c>, leader: Value<'c>) -> bool {
        let lhs = self.number(value);
        let rhs = self.number(leader);
        if lhs == rhs {
            return false;
        }
        self.parents[lhs.max(rhs)] = lhs.min(rhs);
        true
    }

    fn solve(&mut self, dom: &DominatorTree<'c>, cfg: &CfgGraph<'_, 'c>) {
        let mut expressions = HashMap::new();
        loop {
            let mut changed = false;
            expressions.clear();
            for &block in dom.reverse_post_order() {
                if block != dom.root() {
                    changed |= self.number_arguments(block, dom, cfg, &mut expressions);
                }
                for op in block.operations().filter(|op| op.is_cse_candidate()) {
                    let mut operands: Vec<_> = op
                        .operands()
                        .map(|operand| self.number(operand.value()))
                        .collect();
                    if op.is_commutative() && operands.len() == 2 {
                        operands.sort_unstable();
                    }
                    let result = op.result().value();
                    let key = Expression::Operation(op.into(), operands);
                    let leader = *expressions.entry(key).or_insert(result);
                    changed |= self.merge(result, leader);
                }
            }
            // Merges can change keys already seen, including values on backedges.
            // Each changing round reduces the number of classes.
            if !changed {
                break;
            }
        }
    }

    fn number_arguments(
        &mut self,
        block: BlockRef<'c>,
        dom: &DominatorTree<'c>,
        cfg: &CfgGraph<'_, 'c>,
        expressions: &mut HashMap<Expression<'c>, Value<'c>>,
    ) -> bool {
        let mut changed = false;
        for arg in block.arguments() {
            let value = arg.value();
            let incoming: Vec<_> = cfg
                .incoming_values(arg)
                .filter(|(edge, _)| dom.is_reachable(edge.source))
                .map(|(_, input)| input)
                .collect();
            let numbers: Vec<_> = incoming.iter().map(|&input| self.number(input)).collect();

            // A direct self input carries the previous value of this argument.
            let mut other_inputs = incoming
                .iter()
                .copied()
                .zip(numbers.iter().copied())
                .filter(|&(input, _)| input != value);
            if let Some((first, number)) = other_inputs.next()
                && other_inputs.all(|(_, next)| next == number)
            {
                changed |= self.merge(value, first);
            }

            // Keep edge order. In particular, two edges from the same source
            // can supply different values to the same destination.
            let key = Expression::BlockArgument(block, value.ty(), numbers);
            let leader = *expressions.entry(key).or_insert(value);
            changed |= self.merge(value, leader);
        }
        changed
    }

    fn eliminate(&mut self, dom: &DominatorTree<'c>) -> PreservedAnalyses {
        let mut available = vec![None; self.parents.len()];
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

    fn hoist_shared(
        &mut self,
        dom: &DominatorTree<'c>,
        motion: &motion::CodeMotion<'_, 'c>,
    ) -> bool {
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
        let mut numbering = Numbering::new(dom.reverse_post_order());
        numbering.solve(dom, &cfg.graph(f));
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
