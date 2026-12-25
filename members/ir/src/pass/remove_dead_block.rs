use crate::{
    Function, Terminator,
    analysis::{FunctionAnalysisManager, FunctionPass, PreservedAnalyses},
};
use hashbrown::HashSet;
use vanad_support::graph::depth_first;

/// Removes blocks unreachable from the function entry.
pub struct RemoveDeadBlock;

impl FunctionPass for RemoveDeadBlock {
    fn run_with_analyses<'a>(
        &mut self,
        function: &mut Function<'a>,
        _: &mut FunctionAnalysisManager<'a>,
    ) -> PreservedAnalyses {
        let reachable: HashSet<_> = depth_first(function, function.entry()).collect();
        let dead: Vec<_> = function
            .blocks()
            .iter()
            .copied()
            .filter(|block| !reachable.contains(block))
            .collect();
        if dead.is_empty() {
            return PreservedAnalyses::All;
        }

        // Drop uses across the entire dead region before unlinking definitions.
        for &block in &dead {
            block.set_terminator(Terminator::Unreachable);
            for op in block.operations() {
                op.detach_operands();
            }
        }
        for block in dead {
            while let Some(op) = block.operations().next() {
                op.unlink();
            }
        }
        function.retain_blocks(|block| reachable.contains(block));
        PreservedAnalyses::None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Constant, Context, OpKind,
        pass::{Mem2Reg, PassManager, Sccp},
    };
    use pin_init::PtrPinWith;

    #[test]
    fn removes_folded_branch_after_mem2reg_and_sccp() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let entry = ctx.create_block();
        let live = ctx.create_block();
        let dead = ctx.create_block();
        let join = ctx.create_block();
        let constant = |ty, value| {
            entry
                .append_constant(ty, Constant::Integer(&[value]))
                .result()
                .value()
        };
        let one = constant(ctx.i1_ty(), 1);
        let zero = constant(ctx.i1_ty(), 0);
        let count = entry
            .append_constant(ctx.i32_ty(), Constant::Integer(&1u32.to_le_bytes()))
            .result()
            .value();
        let slot = entry.append_alloca(ctx.i1_ty(), count, 1).result().value();
        entry.append_store(slot, one, 1, false);
        let condition = entry
            .append_load(slot, ctx.i1_ty(), 1, false)
            .result()
            .value();
        entry.set_terminator(Terminator::Conditional {
            condition,
            yes: live.edge(&[]),
            no: dead.edge(&[]),
        });
        live.append_store(slot, one, 1, false);
        live.set_terminator(Terminator::Branch(join.edge(&[])));
        dead.append_store(slot, zero, 1, false);
        dead.append_call("side_effect", ctx.void_ty(), &[zero]);
        dead.set_terminator(Terminator::Branch(join.edge(&[])));
        let result = join
            .append_load(slot, ctx.i1_ty(), 1, false)
            .result()
            .value();
        join.set_terminator(Terminator::Return(Some(result)));
        let mut function = Function::new(ctx.symbol("folded_branch"), ctx.i1_ty(), entry);
        for block in [dead, live, join] {
            function.append_block(block);
        }

        let mut pipeline = PassManager::default();
        pipeline.add(Mem2Reg);
        pipeline.add(Sccp);
        pipeline.add(RemoveDeadBlock);
        pipeline.run(&mut function);

        function.verify().unwrap();
        assert_eq!(function.blocks(), &[entry, live, join]);
        assert_eq!(entry.terminator().successor(0).unwrap().destination, live);
        assert!(matches!(entry.terminator(), Terminator::Branch(_)));
        assert!(dead.operations().next().is_none());
        assert!(zero.use_empty());
        let Terminator::Return(Some(result)) = join.terminator() else {
            panic!("expected a return value");
        };
        assert_eq!(
            result.value().get_defining_op().unwrap().kind(),
            OpKind::Constant(&Constant::Integer(&[1]))
        );
        assert!(matches!(
            RemoveDeadBlock.run_with_analyses(&mut function, &mut Default::default()),
            PreservedAnalyses::All
        ));
    }
}
