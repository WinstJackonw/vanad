//! Common subexpression elimination over the dominator tree.
use crate::{
    Function, Op, OperationEquivalence,
    analysis::{FunctionAnalysisManager, FunctionPass, PreservedAnalyses},
};
use hashbrown::HashSet;
use std::hash::{Hash, Hasher};

pub struct Cse;

// Keys borrow mutable IR. In SSA order, replacing a later definition cannot
// change the operands of any operation already on the dominator path.
#[derive(Clone, Copy)]
struct Key<'c>(Op<'c>);

impl PartialEq for Key<'_> {
    fn eq(&self, other: &Self) -> bool {
        OperationEquivalence::is_equivalent(self.0, other.0)
    }
}
impl Eq for Key<'_> {}
impl Hash for Key<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        OperationEquivalence::hash(self.0, state);
    }
}

impl FunctionPass for Cse {
    fn run_with_analyses<'c>(
        &mut self,
        f: &mut Function<'c>,
        analyses: &mut FunctionAnalysisManager<'c>,
    ) -> PreservedAnalyses {
        Self::run_filtered(f, analyses, |_| true)
    }
}

impl Cse {
    pub(super) fn run_filtered<'c>(
        f: &Function<'c>,
        analyses: &FunctionAnalysisManager<'c>,
        include: impl Fn(Op<'c>) -> bool,
    ) -> PreservedAnalyses {
        let dom = analyses.dominator_tree(f);
        let mut available = HashSet::new();
        let mut path = Vec::new();
        let mut work = vec![(dom.root(), 0)];
        let mut preserved = PreservedAnalyses::All;
        while let Some((block, mark)) = work.pop() {
            // Restore the parent's scope before visiting a sibling.
            for key in path.drain(mark..) {
                available.remove(&key);
            }
            for op in block.operations() {
                if !op.is_cse_candidate() || !include(op) {
                    continue;
                }
                let leader = available.get_or_insert(Key(op)).0;
                if leader == op {
                    path.push(Key(op));
                } else {
                    op.result()
                        .value()
                        .replace_all_uses_with(leader.result().value());
                    op.erase();
                    preserved = PreservedAnalyses::Cfg;
                }
            }
            work.extend(dom.children(block).map(|child| (child, path.len())));
        }
        preserved
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinOp, Constant, Context, Terminator};
    use pin_init::PtrPinWith;

    #[test]
    fn cascades_through_commuted_operands_without_leaking_between_siblings() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let entry = ctx.create_block();
        let left = ctx.create_block();
        let right = ctx.create_block();
        let ty = ctx.i32_ty();
        let cond = entry.append_argument(ctx.i1_ty()).value();
        let x = entry.append_argument(ty).value();
        let y = entry.append_argument(ty).value();
        let sum = entry.append_binary(BinOp::Add, x, y).result().value();
        entry.set_terminator(Terminator::Conditional {
            condition: cond,
            yes: left.edge(&[]),
            no: right.edge(&[]),
        });
        let mut f = Function::new(ctx.symbol("siblings"), ty, entry);
        for block in [left, right] {
            f.append_block(block);
            let product = block.append_binary(BinOp::Mul, sum, x);
            let other = block.append_binary(BinOp::Add, y, x);
            let duplicate = block.append_binary(BinOp::Mul, x, other.result().value());
            block.set_terminator(Terminator::Return(Some(duplicate.result().value())));
            assert!(product.result().value().use_empty());
        }
        f.verify().unwrap();
        let mut analyses = FunctionAnalysisManager::default();
        assert!(matches!(
            Cse.run_with_analyses(&mut f, &mut analyses),
            PreservedAnalyses::Cfg
        ));
        f.verify().unwrap();
        for block in [left, right] {
            assert_eq!(block.operations().count(), 1);
            let Terminator::Return(Some(ret)) = block.terminator() else {
                panic!()
            };
            assert_eq!(
                ret.value(),
                block.operations().next().unwrap().result().value()
            );
        }
        assert!(matches!(
            Cse.run_with_analyses(&mut f, &mut analyses),
            PreservedAnalyses::All
        ));
    }

    #[test]
    fn keeps_distinct_flags_order_and_effects() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let b = ctx.create_block();
        let ty = ctx.i32_ty();
        let x = b.append_argument(ty).value();
        let y = b.append_argument(ty).value();
        b.append_binary(BinOp::Sub, x, y);
        b.append_binary(BinOp::Sub, y, x);
        b.append_binary(BinOp::Sub, x, y).set_flags(1);
        let one = b
            .append_constant(ty, Constant::Integer(&1u32.to_le_bytes()))
            .result()
            .value();
        let ptr = b.append_alloca(ty, one, 4).result().value();
        let undef = b.append_constant(ty, Constant::Undef).result().value();
        for _ in 0..2 {
            b.append_alloca(ty, one, 4);
            b.append_freeze(undef);
            b.append_call("foo", ty, &[x]);
            b.append_load(ptr, ty, 4, false);
            b.append_store(ptr, x, 4, false);
        }
        b.set_terminator(Terminator::Return(Some(x)));
        let mut f = Function::new(ctx.symbol("effects"), ty, b);
        let before: Vec<_> = b.operations().collect();
        Cse.run(&mut f);
        assert_eq!(b.operations().collect::<Vec<_>>(), before);
        f.verify().unwrap();
    }
}
