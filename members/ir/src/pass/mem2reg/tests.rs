use crate::{
    BinOp, BlockRef, Constant, Context, Function, OpKind, Terminator, Value,
    analysis::{FunctionAnalysisManager, PreservedAnalyses},
    pass::{FunctionPass, Mem2Reg, PassManager},
};
use pin_init::PtrPinWith;

fn word<'c>(ctx: &'c Context, block: BlockRef<'c>, value: u32) -> Value<'c> {
    block
        .append_constant(ctx.i32_ty(), Constant::Integer(&value.to_le_bytes()))
        .result()
        .value()
}

fn returned(block: BlockRef<'_>) -> Value<'_> {
    let Terminator::Return(Some(value)) = block.terminator() else {
        panic!("expected a return value");
    };
    value.value()
}

fn assert_undef(value: Value<'_>) {
    assert_eq!(
        value.get_defining_op().unwrap().kind(),
        OpKind::Constant(&Constant::Undef)
    );
}

#[test]
fn switch_keeps_parallel_edge_arguments_and_fills_unreachable_edge() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let write = ctx.create_block();
    let join = ctx.create_block();
    let dead = ctx.create_block();
    let selector = entry.append_argument(ctx.i32_ty()).value();
    let one = word(&ctx, entry, 1);
    let two = word(&ctx, entry, 2);
    let ptr = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    let original = join.append_argument(ctx.i32_ty()).value();
    entry.set_switch(
        selector,
        join.edge(&[one]),
        &[(1, join.edge(&[two])), (2, write.edge(&[]))],
    );
    write.append_store(ptr, two, 4, false);
    write.set_terminator(Terminator::Branch(join.edge(&[one])));
    let dead_load = dead
        .append_load(ptr, ctx.i32_ty(), 4, false)
        .result()
        .value();
    dead.set_terminator(Terminator::Branch(join.edge(&[dead_load])));
    let load = join
        .append_load(ptr, ctx.i32_ty(), 4, false)
        .result()
        .value();
    let sum = join.append_binary(BinOp::Add, original, load);
    join.set_terminator(Terminator::Return(Some(sum.result().value())));
    let mut function = Function::new(ctx.symbol("switch_join"), ctx.i32_ty(), entry);
    for block in [write, join, dead] {
        function.append_block(block);
    }
    function.verify().unwrap();

    let mut analyses = FunctionAnalysisManager::default();
    let original_edges = analyses.cfg(&function).incoming_edges(join).to_vec();
    assert!(matches!(
        Mem2Reg.run_with_analyses(&mut function, &mut analyses),
        PreservedAnalyses::Cfg
    ));
    assert_eq!(analyses.cfg(&function).incoming_edges(join), original_edges);
    function.verify().unwrap();

    let args: Vec<_> = join.arguments().map(|arg| arg.value()).collect();
    let [original_after, promoted] = args.as_slice() else {
        panic!("expected one new block argument");
    };
    assert_eq!(*original_after, original);
    assert_eq!(sum.operands().nth(1).unwrap().value(), *promoted);
    let entry_term = entry.terminator();
    assert!(matches!(
        entry_term,
        Terminator::Switch {
            cases: [(1, _), (2, _)],
            ..
        }
    ));
    for (i, expected) in [one, two].into_iter().enumerate() {
        let args = entry_term.successor(i).unwrap().arguments;
        assert_eq!(args[0].value(), expected);
        assert_undef(args[1].value());
    }
    let edge = write.terminator();
    let args = edge.successor(0).unwrap().arguments;
    assert_eq!([args[0].value(), args[1].value()], [one, two]);
    for arg in dead.terminator().successor(0).unwrap().arguments {
        assert_undef(arg.value());
        assert_eq!(arg.value().block(), dead);
    }
    assert!(ptr.use_empty());
    assert!(write.operations().next().is_none());
}

#[test]
fn loop_carries_live_slots_only() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let header = ctx.create_block();
    let body = ctx.create_block();
    let exit = ctx.create_block();
    let condition = entry.append_argument(ctx.i1_ty()).value();
    let one = word(&ctx, entry, 1);
    let live = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    let dead = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    entry.append_store(live, one, 4, false);
    entry.append_store(dead, one, 4, false);
    entry.set_terminator(Terminator::Branch(header.edge(&[])));
    let load = header
        .append_load(live, ctx.i32_ty(), 4, false)
        .result()
        .value();
    let increment = header.append_binary(BinOp::Add, load, one);
    header.set_terminator(Terminator::Conditional {
        condition,
        yes: body.edge(&[]),
        no: exit.edge(&[]),
    });
    let next = increment.result().value();
    body.append_store(live, next, 4, false);
    body.append_store(dead, next, 4, false);
    body.set_terminator(Terminator::Branch(header.edge(&[])));
    exit.set_terminator(Terminator::Return(Some(load)));
    let mut function = Function::new(ctx.symbol("loop_slots"), ctx.i32_ty(), entry);
    for block in [header, exit, body] {
        function.append_block(block);
    }
    let mut pipeline = PassManager::default();
    pipeline.add(Mem2Reg);
    pipeline.run(&mut function);
    function.verify().unwrap();

    let args: Vec<_> = header.arguments().map(|arg| arg.value()).collect();
    assert_eq!(args, [returned(exit)]);
    assert_eq!(increment.operands().next().unwrap().value(), args[0]);
    assert_eq!(
        entry.terminator().successor(0).unwrap().arguments[0].value(),
        one
    );
    assert_eq!(
        body.terminator().successor(0).unwrap().arguments[0].value(),
        next
    );
    assert!(body.operations().next().is_none());
    assert_eq!(entry.operations().count(), 1);
}

#[test]
fn promotes_pointer_slots_to_a_fixed_point() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let one = word(&ctx, entry, 1);
    let slot = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    let pointer = entry.append_alloca(ctx.ptr_ty(), one, 8).result().value();
    entry.append_store(pointer, slot, 8, false);
    let indirect = entry
        .append_load(pointer, ctx.ptr_ty(), 8, false)
        .result()
        .value();
    entry.append_store(indirect, one, 4, false);
    let result = entry
        .append_load(indirect, ctx.i32_ty(), 4, false)
        .result()
        .value();
    let mut function = Function::single("pointer_slot", entry, Some(result));

    Mem2Reg.run(&mut function);
    function.verify().unwrap();
    assert_eq!(function.returned(), Some(one));
    assert_eq!(entry.operations().count(), 1);
    assert!(matches!(
        Mem2Reg.run_with_analyses(&mut function, &mut FunctionAnalysisManager::default()),
        PreservedAnalyses::All
    ));
}

#[test]
fn keeps_volatile_escaping_and_multi_element_slots() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let one = word(&ctx, entry, 1);
    let two = word(&ctx, entry, 2);
    let volatile = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    let escaping = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    let multiple = entry.append_alloca(ctx.i32_ty(), two, 4).result().value();
    entry.append_store(volatile, one, 4, true);
    entry.append_call("escape", ctx.void_ty(), &[escaping]);
    entry.append_store(multiple, two, 4, false);
    let mut function = Function::single("keep_slots", entry, None);
    let before: Vec<_> = entry.operations().collect();
    assert!(matches!(
        Mem2Reg.run_with_analyses(&mut function, &mut FunctionAnalysisManager::default()),
        PreservedAnalyses::All
    ));
    assert_eq!(entry.operations().collect::<Vec<_>>(), before);
    function.verify().unwrap();
}

#[test]
fn removes_unused_alloca_with_dynamic_count() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let count = entry.append_argument(ctx.i32_ty()).value();
    entry.append_alloca(ctx.i32_ty(), count, 4);
    let mut function = Function::single("unused", entry, None);
    function.verify().unwrap();
    assert!(matches!(
        Mem2Reg.run_with_analyses(&mut function, &mut FunctionAnalysisManager::default()),
        PreservedAnalyses::Cfg
    ));
    assert!(entry.operations().next().is_none());
    function.verify().unwrap();
}

#[test]
fn single_block_forwards_in_program_order() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let one = word(&ctx, entry, 1);
    let two = word(&ctx, entry, 2);
    let ptr = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    let load = || {
        entry
            .append_load(ptr, ctx.i32_ty(), 4, false)
            .result()
            .value()
    };
    let initial = load();
    entry.append_store(ptr, one, 4, false);
    let first = load();
    entry.append_store(ptr, two, 4, false);
    let last = load();
    let call = entry.append_call("consume", ctx.void_ty(), &[initial, first]);
    let mut function = Function::single("ordered", entry, Some(last));
    Mem2Reg.run(&mut function);
    function.verify().unwrap();
    let mut args = call.operands();
    assert_undef(args.next().unwrap().value());
    assert_eq!(args.next().unwrap().value(), one);
    assert_eq!(returned(entry), two);
}

#[test]
fn single_block_loop_reads_previous_store() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let body = ctx.create_block();
    let exit = ctx.create_block();
    let condition = entry.append_argument(ctx.i1_ty()).value();
    let one = word(&ctx, entry, 1);
    let ptr = entry.append_alloca(ctx.i32_ty(), one, 4).result().value();
    entry.set_terminator(Terminator::Branch(body.edge(&[])));
    let old = body
        .append_load(ptr, ctx.i32_ty(), 4, false)
        .result()
        .value();
    body.append_store(ptr, one, 4, false);
    body.set_terminator(Terminator::Conditional {
        condition,
        yes: body.edge(&[]),
        no: exit.edge(&[]),
    });
    exit.set_terminator(Terminator::Return(Some(old)));
    let mut function = Function::new(ctx.symbol("local_loop"), ctx.i32_ty(), entry);
    function.append_block(body);
    function.append_block(exit);
    Mem2Reg.run(&mut function);
    function.verify().unwrap();
    assert_eq!(returned(exit), body.arguments().next().unwrap().value());
    assert_undef(entry.terminator().successor(0).unwrap().arguments[0].value());
    assert_eq!(
        body.terminator().successor(0).unwrap().arguments[0].value(),
        one
    );
}
