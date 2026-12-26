use crate::{
    BinOp, BlockRef, Op, OpKind, User,
    analysis::{ControlFlowGraph, DominatorTree},
};
use hashbrown::{HashMap, HashSet};

pub(in crate::pass) fn can_move(op: Op<'_>) -> bool {
    use BinOp::*;
    // A placement can execute on paths where the instruction did not run before.
    // Only operations that can be speculated belong here.
    matches!(
        op.kind(),
        OpKind::Constant(_)
            | OpKind::Binary(
                Add | Sub
                    | Mul
                    | Shl
                    | LShr
                    | AShr
                    | And
                    | Or
                    | Xor
            // WARN: Like CSE implmnetation, fast-math skip exception
                    | FAdd
                    | FSub
                    | FMul
                    | FDiv
                    | FRem
            )
            | OpKind::Cast(_)
            | OpKind::FNeg
            | OpKind::GetElementPtr(_)
            | OpKind::Select
            | OpKind::ICmp(_)
            | OpKind::FCmp(_)
            | OpKind::ExtractValue(_)
            | OpKind::InsertValue(_)
            | OpKind::ExtractElement
            | OpKind::InsertElement
            | OpKind::ShuffleVector
    )
}

pub(super) struct CodeMotion<'a, 'c> {
    dom: &'a DominatorTree<'c>,
    loop_depth: HashMap<BlockRef<'c>, usize>,
}

impl<'a, 'c> CodeMotion<'a, 'c> {
    pub(super) fn new(dom: &'a DominatorTree<'c>, cfg: &ControlFlowGraph<'c>) -> Self {
        let mut loop_depth = HashMap::new();
        let mut members = HashSet::new();
        let mut work = Vec::new();
        for &header in dom.reverse_post_order() {
            work.extend(
                cfg.incoming_edges(header)
                    .iter()
                    .map(|edge| edge.source)
                    .filter(|&source| dom.dominates(header, source)),
            );
            if work.is_empty() {
                continue;
            }
            // Multiple backedges to the same header belong to one natural loop.
            members.insert(header);
            while let Some(block) = work.pop() {
                if dom.dominates(header, block) && members.insert(block) {
                    work.extend(cfg.incoming_edges(block).iter().map(|edge| edge.source));
                }
            }
            for block in members.drain() {
                *loop_depth.entry(block).or_default() += 1;
            }
        }
        Self { dom, loop_depth }
    }

    fn depth(&self, block: BlockRef<'c>) -> usize {
        self.loop_depth.get(&block).copied().unwrap_or_default()
    }

    fn common_dominator(&self, mut left: BlockRef<'c>, right: BlockRef<'c>) -> BlockRef<'c> {
        while !self.dom.dominates(left, right) {
            left = self.dom.immediate_dominator(left).unwrap();
        }
        left
    }

    pub(super) fn shared_placement(&self, ops: &[Op<'c>]) -> Option<(Op<'c>, BlockRef<'c>)> {
        if ops.len() < 2 {
            return None;
        }
        let block = ops
            .iter()
            .map(|op| op.block())
            .reduce(|left, right| self.common_dominator(left, right))?;
        // Appending the leader must place it before every original evaluation.
        if ops
            .iter()
            .any(|op| op.block() == block || self.depth(op.block()) < self.depth(block))
        {
            return None;
        }
        let leader = ops.iter().copied().find(|op| {
            op.operands()
                .all(|input| self.dom.dominates(input.value().block(), block))
        })?;
        Some((leader, block))
    }

    pub(super) fn schedule(&self) -> bool {
        let mut earliest = HashMap::new();
        let mut movable = Vec::new();
        // Dominance order is also def-before-use for instruction operands.
        for op in self
            .dom
            .reverse_post_order()
            .iter()
            .flat_map(|b| b.operations())
        {
            let result = op.result().value();
            if !can_move(op)
                || result.use_empty()
                || result
                    .uses()
                    .any(|operand| !self.dom.is_reachable(operand.owner().block()))
            {
                continue;
            }
            let mut block = self.dom.root();
            for operand in op.operands() {
                let value = operand.value();
                let input = value
                    .get_defining_op()
                    .and_then(|def| earliest.get(&def).copied())
                    .unwrap_or_else(|| value.block());
                if self.dom.strictly_dominates(block, input) {
                    block = input;
                }
            }
            earliest.insert(op, block);
            movable.push(op);
        }

        let mut placement = HashMap::new();
        for &op in movable.iter().rev() {
            let use_blocks = op
                .result()
                .value()
                .uses()
                .map(|operand| match operand.owner() {
                    User::Op(user) => placement
                        .get(&user)
                        .copied()
                        .unwrap_or_else(|| user.block()),
                    // A branch argument is evaluated in the edge's source block.
                    User::Terminator(block) => block,
                });
            let latest = use_blocks
                .reduce(|left, right| self.common_dominator(left, right))
                .unwrap();
            let mut best = latest;
            let mut block = latest;
            while block != earliest[&op] {
                block = self.dom.immediate_dominator(block).unwrap();
                // On equal loop depth, keep the definition close to its uses.
                if self.depth(block) < self.depth(best) {
                    best = block;
                }
            }
            placement.insert(op, best);
        }

        let mut changed = false;
        for op in movable.into_iter().rev() {
            let block = placement[&op];
            if block != op.block() {
                let mut users =
                    op.result()
                        .value()
                        .uses()
                        .filter_map(|operand| match operand.owner() {
                            User::Op(user) if user.block() == block => Some(user),
                            _ => None,
                        });
                let before = users.next().and_then(|first| {
                    if let Some(second) = users.next() {
                        let local_users: HashSet<_> =
                            [first, second].into_iter().chain(users).collect();
                        block.operations().find(|user| local_users.contains(user))
                    } else {
                        Some(first)
                    }
                });
                op.move_before(block, before);
                changed = true;
            }
        }
        changed
    }
}
