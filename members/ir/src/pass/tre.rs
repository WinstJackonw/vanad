//! Convert direct self calls immediately followed by a return into loop backedges.

use crate::{
    BlockRef, Callee, Function, Op, OpKind, Operand, TailCallKind, Terminator, Type,
    analysis::{FunctionAnalysisManager, FunctionPass, PreservedAnalyses},
};

pub struct Tre;

fn tail_call<'a>(f: &Function<'a>, block: BlockRef<'a>) -> Option<Op<'a>> {
    let Terminator::Return(returned) = block.terminator() else {
        return None;
    };
    let call = block.operations().last()?;
    if call.kind() != OpKind::Call(Callee::Direct(f.symbol()))
        || call.tail_call_kind() == TailCallKind::NoTail
        || call.calling_convention() != f.attributes().properties.calling_convention
        || call.variadic_fixed_count().is_some()
        || !call
            .operands()
            .map(|operand| operand.value().ty())
            .eq(f.parameters().map(|param| param.ty()))
    {
        return None;
    }

    let result = call.result().value();
    if result.ty() != f.return_type() {
        return None;
    }
    match returned {
        Some(operand) => (operand.value() == result && result.uses().eq([operand])).then_some(call),
        None => (matches!(result.ty().as_type(), Type::Void) && result.use_empty()).then_some(call),
    }
}

impl FunctionPass for Tre {
    fn run_with_analyses<'a>(
        &mut self,
        f: &mut Function<'a>,
        _: &mut FunctionAnalysisManager<'a>,
    ) -> PreservedAnalyses {
        // Variadic arguments and ABI attributes can require work at each call boundary.
        if f.is_variadic()
            || f.attributes()
                .parameter_attributes
                .iter()
                .any(|attrs| !attrs.is_empty())
        {
            return PreservedAnalyses::All;
        }
        let calls: Vec<_> = f.blocks().iter().filter_map(|&b| tail_call(f, b)).collect();
        // Keep separate activation frames for functions with stack allocations.
        if calls.is_empty()
            || f.blocks()
                .iter()
                .flat_map(|block| block.operations())
                .any(|op| matches!(op.kind(), OpKind::Alloca { .. }))
        {
            return PreservedAnalyses::All;
        }

        // The original entry arguments already dominate the body and serve as loop arguments.
        let header = f.entry();
        let entry = f.context().create_block();
        let arguments: Vec<_> = header
            .arguments()
            .map(|arg| entry.append_argument(arg.ty()).value())
            .collect();
        entry.set_terminator(Terminator::Branch(header.edge(&arguments)));
        f.prepend_entry(entry);

        for call in calls {
            let arguments: Vec<_> = call.operands().map(Operand::value).collect();
            call.block()
                .set_terminator(Terminator::Branch(header.edge(&arguments)));
            call.erase();
        }
        PreservedAnalyses::None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinOp, Constant, Context, Value, pass::PassManager};
    use pin_init::PtrPinWith;

    fn assert_branch<'a>(block: BlockRef<'a>, destination: BlockRef<'a>, args: &[Value<'a>]) {
        let Terminator::Branch(edge) = block.terminator() else {
            panic!("expected a branch to the loop header");
        };
        assert_eq!(edge.destination, destination);
        assert!(
            edge.arguments
                .iter()
                .copied()
                .map(Operand::value)
                .eq(args.iter().copied())
        );
    }

    #[test]
    fn carries_arguments_from_multiple_tail_calls() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let word = ctx.i32_ty();
        let symbol = ctx.symbol("recur");
        let header = ctx.create_block();
        let n = header.append_argument(word).value();
        let x = header.append_argument(word).value();
        let first = ctx.create_block();
        let second = ctx.create_block();
        let exit = ctx.create_block();
        let mut f = Function::new(symbol, word, header);
        for block in [first, second, exit] {
            f.append_block(block);
        }
        let one = header
            .append_constant(word, Constant::Integer(&1u32.to_le_bytes()))
            .result()
            .value();
        header.set_switch(
            n,
            second.edge(&[]),
            &[(0, exit.edge(&[])), (1, first.edge(&[]))],
        );
        exit.set_terminator(Terminator::Return(Some(x)));
        let next = second.append_binary(BinOp::Sub, n, one).result().value();
        let calls = [(first, [x, n]), (second, [next, n])].map(|(block, args)| {
            let call = block.append_symbol_call(symbol, word, &args);
            block.set_terminator(Terminator::Return(Some(call.result().value())));
            (call, args)
        });
        let signature = f.signature();
        let mut analyses = FunctionAnalysisManager::default();
        analyses.cfg(&f);
        let preserved = Tre.run_with_analyses(&mut f, &mut analyses);
        assert!(matches!(preserved, PreservedAnalyses::None));
        analyses.invalidate(preserved);
        let cfg = analyses.cfg(&f);
        assert_eq!(cfg.incoming_edges(header).len(), 3);
        assert!(cfg.incoming_edges(f.entry()).is_empty());
        assert_eq!(f.blocks(), &[f.entry(), header, first, second, exit]);
        assert_eq!(f.signature(), signature);
        f.verify().unwrap();

        let parameters: Vec<_> = f.parameters().map(|arg| arg.value()).collect();
        assert_branch(f.entry(), header, &parameters);
        for (call, args) in calls {
            assert_branch(call.block(), header, &args);
            assert!(call.result().value().use_empty());
            assert!(!call.block().operations().any(|op| op == call));
        }
        assert!(matches!(exit.terminator(), Terminator::Return(Some(arg)) if arg.value() == x));
    }

    #[test]
    fn converts_a_void_call_in_the_original_entry_once() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let entry = ctx.create_block();
        entry.append_call("recur", ctx.void_ty(), &[]);
        let mut f = Function::single("recur", entry, None);
        let mut pipeline = PassManager::default();
        pipeline.add(Tre);
        pipeline.run(&mut f);
        let new_entry = f.entry();
        pipeline.run(&mut f);
        assert_ne!(entry, new_entry);
        assert_eq!(f.blocks(), &[new_entry, entry]);
        assert!(entry.operations().next().is_none());
        assert!(
            matches!(entry.terminator(), Terminator::Branch(edge) if edge.destination == entry)
        );
        f.verify().unwrap();
    }

    #[test]
    fn keeps_calls_that_are_not_tail_self_calls() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let word = ctx.i32_ty();

        let entry = ctx.create_block();
        let call = entry.append_call("recur", word, &[]);
        let value = call.result().value();
        let add = entry.append_binary(BinOp::Add, value, value);
        let mut f = Function::single("recur", entry, Some(add.result().value()));
        Tre.run(&mut f);
        assert_eq!(f.blocks(), &[entry]);
        assert_eq!(entry.operations().collect::<Vec<_>>(), [call, add]);

        for (callee, kind) in [
            ("other", TailCallKind::Tail),
            ("recur", TailCallKind::NoTail),
        ] {
            let entry = ctx.create_block();
            let call = entry.append_call(callee, word, &[]);
            call.set_tail_call_kind(kind);
            let mut f = Function::single("recur", entry, Some(call.result().value()));
            Tre.run(&mut f);
            assert_eq!(f.blocks(), &[entry]);
            assert_eq!(entry.operations().next(), Some(call));
        }
    }

    #[test]
    fn keeps_distinct_stack_frames() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let word = ctx.i32_ty();
        let entry = ctx.create_block();
        let count = entry.append_argument(word).value();
        let slot = entry.append_alloca(word, count, 0);
        let call = entry.append_call("recur", ctx.void_ty(), &[count]);
        let mut f = Function::single("recur", entry, None);
        Tre.run(&mut f);
        assert_eq!(f.blocks(), &[entry]);
        assert_eq!(entry.operations().collect::<Vec<_>>(), [slot, call]);
    }
}
