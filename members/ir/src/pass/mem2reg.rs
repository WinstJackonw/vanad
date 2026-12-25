//! Promote entry-block stack slots to SSA values and block arguments.
use crate::{
    BlockRef, Constant, Edge, Function, Op, OpKind, Operand, Terminator, Ty, User, Value,
    analysis::{
        ControlFlowGraph, DominanceFrontier, DominatorTree, FunctionAnalysisManager, FunctionPass,
        PreservedAnalyses,
    },
};
use hashbrown::{HashMap, HashSet};

/// Promotes single-element allocas accessed only by direct, type-matching,
/// nonvolatile loads and stores. Uninitialized values become typed `undef`.
pub struct Mem2Reg;

struct Slot<'c> {
    alloca: Op<'c>,
    ty: Ty<'c>,
    definitions: Vec<usize>,
    upward_uses: Vec<usize>,
}

fn promotable_slots<'c>(f: &Function<'c>, blocks: &HashSet<BlockRef<'c>>) -> Vec<Slot<'c>> {
    f.entry()
        .operations()
        .filter_map(|alloca| {
            let OpKind::Alloca { element, .. } = alloca.kind() else {
                return None;
            };
            let count = alloca.operands().next().unwrap().value();
            let count_op = count.get_defining_op()?;
            if alloca.flags() != 0
                || count_op.flags() != 0
                || !matches!(count_op.kind(), OpKind::Constant(Constant::Integer([1, rest @ ..]))
                    if rest.iter().all(|&byte| byte == 0))
            {
                return None;
            }
            let ptr = alloca.result().value();
            let promotable = ptr.uses().all(|use_| {
                let User::Op(op) = use_.owner() else {
                    return false;
                };
                let mut operands = op.operands();
                if !blocks.contains(&op.block()) || op.flags() != 0 || operands.next() != Some(use_)
                {
                    return false;
                }
                match op.kind() {
                    OpKind::Load {
                        volatile: false, ..
                    } => op.result().value().ty() == element,
                    OpKind::Store {
                        volatile: false, ..
                    } => operands
                        .next()
                        .is_some_and(|value| value.value() != ptr && value.value().ty() == element),
                    _ => false,
                }
            });
            promotable.then(|| Slot {
                alloca,
                ty: element,
                definitions: Vec::new(),
                upward_uses: Vec::new(),
            })
        })
        .collect()
}

fn place_arguments<'c>(
    slot: &Slot<'c>,
    number: usize,
    cfg: &ControlFlowGraph<'c>,
    dom: &DominatorTree<'c>,
    frontier: &DominanceFrontier<'c>,
    phis: &mut HashMap<BlockRef<'c>, Vec<(usize, Value<'c>)>>,
) {
    if slot.definitions.is_empty() || slot.upward_uses.is_empty() {
        return;
    }
    // A block is live-in when a load can be reached before encountering a store.
    let rpo = dom.reverse_post_order();
    let block_at = |i: usize| rpo[i];
    let defs: HashSet<_> = slot.definitions.iter().map(|&i| block_at(i)).collect();
    let mut live: HashSet<_> = slot.upward_uses.iter().map(|&i| block_at(i)).collect();
    let mut work: Vec<_> = slot.upward_uses.iter().map(|&i| block_at(i)).collect();
    while let Some(block) = work.pop() {
        for edge in cfg.incoming_edges(block) {
            let pred = edge.source;
            if dom.is_reachable(pred) && !defs.contains(&pred) && live.insert(pred) {
                work.push(pred);
            }
        }
    }

    // A new block argument is itself a definition for further joins.
    work.extend(slot.definitions.iter().map(|&i| block_at(i)));
    while let Some(block) = work.pop() {
        for &join in frontier.frontier(block) {
            if live.remove(&join) {
                phis.entry(join)
                    .or_default()
                    .push((number, join.append_argument(slot.ty).value()));
                if !defs.contains(&join) {
                    work.push(join);
                }
            }
        }
    }
}

enum Access<'c> {
    Load,
    Store(Value<'c>),
}

fn access<'c>(op: Op<'c>, slots: &HashMap<Value<'c>, usize>) -> Option<(usize, Access<'c>)> {
    let mut operands = op.operands();
    let slot = match op.kind() {
        OpKind::Load { .. } | OpKind::Store { .. } => *slots.get(&operands.next()?.value())?,
        _ => return None,
    };
    let access = match op.kind() {
        OpKind::Load { .. } => Access::Load,
        _ => Access::Store(operands.next()?.value()),
    };
    Some((slot, access))
}

type Phis<'c> = HashMap<BlockRef<'c>, Vec<(usize, Value<'c>)>>;

fn phis_at<'a, 'c>(phis: &'a Phis<'c>, block: BlockRef<'c>) -> &'a [(usize, Value<'c>)] {
    phis.get(&block).map_or(&[], Vec::as_slice)
}

fn rewrite_edges<'c>(
    block: BlockRef<'c>,
    phis: &Phis<'c>,
    mut reaching_value: impl FnMut(usize) -> Value<'c>,
) {
    let term = block.terminator();
    if !term
        .successor_edges()
        .any(|edge| !phis_at(phis, edge.destination).is_empty())
    {
        return;
    }
    let mut rewrite = |edge: Edge<'c, Operand<'c>>| {
        let args = phis_at(phis, edge.destination);
        let values: Vec<_> = edge
            .arguments
            .iter()
            .map(|arg| arg.value())
            .chain(args.iter().map(|&(slot, _)| reaching_value(slot)))
            .collect();
        edge.destination.edge(&values)
    };
    match term {
        Terminator::Branch(edge) => block.set_terminator(Terminator::Branch(rewrite(edge))),
        Terminator::Conditional { condition, yes, no } => {
            block.set_terminator(Terminator::Conditional {
                condition: condition.value(),
                yes: rewrite(yes),
                no: rewrite(no),
            })
        }
        Terminator::Switch {
            value,
            default,
            cases,
        } => {
            let default = rewrite(default);
            let cases: Vec<_> = cases
                .iter()
                .map(|&(key, edge)| (key, rewrite(edge)))
                .collect();
            block.set_switch(value.value(), default, &cases);
        }
        Terminator::Return(_) | Terminator::Unreachable => unreachable!(),
    }
}

fn promote<'c>(
    f: &Function<'c>,
    cfg: &ControlFlowGraph<'c>,
    dom: &DominatorTree<'c>,
    frontier: &DominanceFrontier<'c>,
    mut slots: Vec<Slot<'c>>,
) {
    let by_pointer: HashMap<_, _> = slots
        .iter()
        .map(|s| s.alloca.result().value())
        .zip(0..)
        .collect();
    for (i, &block) in dom.reverse_post_order().iter().enumerate() {
        for op in block.operations() {
            let Some((slot, access)) = access(op, &by_pointer) else {
                continue;
            };
            let slot = &mut slots[slot];
            if slot.definitions.last() == Some(&i) {
                continue;
            }
            match access {
                Access::Store(_) => slot.definitions.push(i),
                Access::Load
                    if !op.result().value().use_empty() && slot.upward_uses.last() != Some(&i) =>
                {
                    slot.upward_uses.push(i)
                }
                Access::Load => {}
            }
        }
    }
    let mut phis = Phis::new();
    for (number, slot) in slots.iter().enumerate() {
        place_arguments(slot, number, cfg, dom, frontier, &mut phis);
    }

    enum Visit<'c> {
        Enter(BlockRef<'c>),
        Exit(usize),
    }
    // Visit unreachable blocks independently to remove their accesses and fill
    // any newly added edge arguments with values defined in the source block.
    let mut work: Vec<_> = f
        .blocks()
        .iter()
        .copied()
        .filter(|&block| !dom.is_reachable(block))
        .rev()
        .map(Visit::Enter)
        .collect();
    work.push(Visit::Enter(dom.root()));
    let mut current = vec![None; slots.len()];
    let mut undo = Vec::new();
    let mut entry_undef = HashMap::new();
    while let Some(visit) = work.pop() {
        let block = match visit {
            Visit::Enter(block) => block,
            Visit::Exit(mark) => {
                while undo.len() > mark {
                    let (slot, previous) = undo.pop().unwrap();
                    current[slot] = previous;
                }
                continue;
            }
        };
        let reachable = dom.is_reachable(block);
        work.push(Visit::Exit(undo.len()));
        if reachable {
            let children: Vec<_> = dom.children(block).collect();
            work.extend(children.into_iter().rev().map(Visit::Enter));
        }

        let mut dead_undef = HashMap::new();
        let (undef_block, undefs) = if reachable {
            (dom.root(), &mut entry_undef)
        } else {
            (block, &mut dead_undef)
        };
        let mut undef = |slot: usize| {
            let ty = slots[slot].ty;
            *undefs.entry(ty).or_insert_with(|| {
                undef_block
                    .insert_constant(ty, Constant::Undef, undef_block.operations().next())
                    .result()
                    .value()
            })
        };

        for &(slot, value) in phis_at(&phis, block) {
            undo.push((slot, current[slot].replace(value)));
        }
        // Capture the next instruction before erasing the current one.
        let mut next = block.operations().next();
        while let Some(op) = next {
            next = op.next();
            let Some((slot, access)) = access(op, &by_pointer) else {
                continue;
            };
            match access {
                Access::Load => {
                    let result = op.result().value();
                    if !result.use_empty() {
                        result.replace_all_uses_with(current[slot].unwrap_or_else(|| undef(slot)));
                    }
                }
                Access::Store(value) if reachable => {
                    undo.push((slot, current[slot].replace(value)))
                }
                Access::Store(_) => {}
            }
            op.erase();
        }
        rewrite_edges(block, &phis, |slot| {
            current[slot].unwrap_or_else(|| undef(slot))
        });
    }

    for slot in slots {
        slot.alloca.erase();
    }
}

impl FunctionPass for Mem2Reg {
    fn run_with_analyses<'c>(
        &mut self,
        f: &mut Function<'c>,
        analyses: &mut FunctionAnalysisManager<'c>,
    ) -> PreservedAnalyses {
        let blocks = f.blocks().iter().copied().collect();
        let mut slots = promotable_slots(f, &blocks);
        if slots.is_empty() {
            return PreservedAnalyses::All;
        }
        let cfg = analyses.cfg(f);
        let dom = analyses.dominator_tree(f);
        let frontier = analyses.dominance_frontier(f);
        while !slots.is_empty() {
            promote(f, cfg, dom, frontier, slots);
            // Promoting a pointer slot can expose direct accesses to another alloca.
            slots = promotable_slots(f, &blocks);
        }
        PreservedAnalyses::Cfg
    }
}

#[cfg(test)]
mod tests;
