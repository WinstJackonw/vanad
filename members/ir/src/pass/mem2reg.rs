//! Promote entry-block stack slots to SSA values and block arguments.
use crate::{
    BlockRef, Constant, Edge, Function, Op, OpKind, Operand, Ty, User, Value,
    analysis::{
        ControlFlowGraph, DominanceFrontier, DominatorTree, FunctionAnalysisManager, FunctionPass,
        PreservedAnalyses,
    },
};
use hashbrown::{HashMap, HashSet};

/// Promotes single-element allocas accessed only by direct, type-matching,
/// nonvolatile loads and stores. Uninitialized values become typed `undef`.
pub struct Mem2Reg;

#[derive(Default)]
struct AccessInfo<'c> {
    first_block: Option<BlockRef<'c>>,
    multiple_blocks: bool,
    has_store: bool,
}

struct Slot<'c> {
    alloca: Op<'c>,
    ty: Ty<'c>,
    info: AccessInfo<'c>,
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
            if alloca.flags() != 0 {
                return None;
            }
            let ptr = alloca.result().value();
            let mut slot = Slot {
                alloca,
                ty: element,
                info: AccessInfo::default(),
                definitions: Vec::new(),
                upward_uses: Vec::new(),
            };
            if ptr.use_empty() {
                return Some(slot);
            }
            let count = alloca.operands().next().unwrap().value();
            let count_op = count.get_defining_op()?;
            if count_op.flags() != 0
                || !matches!(count_op.kind(), OpKind::Constant(Constant::Integer([1, rest @ ..]))
                    if rest.iter().all(|&byte| byte == 0))
            {
                return None;
            }
            let info = &mut slot.info;
            let promotable = ptr.uses().all(|use_| {
                let User::Op(op) = use_.owner() else {
                    return false;
                };
                let mut operands = op.operands();
                if !blocks.contains(&op.block()) || op.flags() != 0 || operands.next() != Some(use_)
                {
                    return false;
                }
                info.multiple_blocks |= *info.first_block.get_or_insert(op.block()) != op.block();
                info.has_store |= matches!(op.kind(), OpKind::Store { .. });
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
            promotable.then_some(slot)
        })
        .collect()
}

fn promote_single_block_allocas<'c>(entry: BlockRef<'c>, slots: &mut Vec<Slot<'c>>) {
    let mut local = HashMap::new();
    let mut blocks = HashSet::new();
    for (index, slot) in slots.iter().enumerate() {
        if slot.info.multiple_blocks {
            continue;
        }
        if let Some(block) = slot.info.first_block {
            blocks.insert(block);
            local.insert(slot.alloca.result().value(), index);
        }
    }

    // Walk each candidate block once, in instruction order rather than use-list order.
    let mut current = Vec::new();
    if !local.is_empty() {
        current.resize(slots.len(), None);
    }
    for block in blocks {
        let mut undefs = HashMap::new();
        let mut next = block.operations().next();
        while let Some(op) = next {
            next = op.next();
            let Some((index, access)) = access(op, &local) else {
                continue;
            };
            let slot = &slots[index];
            match access {
                Access::Store(value) => current[index] = Some(value),
                Access::Load => {
                    // A leading load may read the previous iteration's store.
                    // Leave the entire slot for SSA construction in that case.
                    if current[index].is_none() && slot.info.has_store && block != entry {
                        local.remove(&slot.alloca.result().value());
                        continue;
                    }
                    let result = op.result().value();
                    if !result.use_empty() {
                        let value = current[index].unwrap_or_else(|| {
                            *undefs.entry(slot.ty).or_insert_with(|| {
                                block
                                    .insert_constant(slot.ty, Constant::Undef, Some(op))
                                    .result()
                                    .value()
                            })
                        });
                        result.replace_all_uses_with(value);
                    }
                }
            }
            op.erase();
        }
    }
    // Includes dead allocas that had no accesses to begin with.
    slots.retain(|slot| {
        if slot.alloca.result().value().use_empty() {
            slot.alloca.erase();
            false
        } else {
            true
        }
    });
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
    let rewrite = |edge: Edge<'c, Operand<'c>>| {
        let args = phis_at(phis, edge.destination);
        let values: Vec<_> = edge
            .arguments
            .iter()
            .map(|arg| arg.value())
            .chain(args.iter().map(|&(slot, _)| reaching_value(slot)))
            .collect();
        edge.destination.edge(&values)
    };
    super::rewrite_successors(block, rewrite);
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
        while !slots.is_empty() {
            promote_single_block_allocas(f.entry(), &mut slots);
            if !slots.is_empty() {
                promote(
                    f,
                    analyses.cfg(f),
                    analyses.dominator_tree(f),
                    analyses.dominance_frontier(f),
                    slots,
                );
            }
            // Promoting a pointer slot can expose direct accesses to another alloca.
            slots = promotable_slots(f, &blocks);
        }
        PreservedAnalyses::Cfg
    }
}

#[cfg(test)]
mod tests;
