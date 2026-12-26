use super::*;
use crate::{BinOp, Constant, Context, Terminator};
use pin_init::PtrPinWith;

#[test]
fn hoists_equivalent_expressions_from_siblings() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let ty = ctx.i32_ty();
    let entry = ctx.create_block();
    let left = ctx.create_block();
    let right = ctx.create_block();
    let join = ctx.create_block();
    let unreachable = ctx.create_block();
    let cond = entry.append_argument(ctx.i1_ty()).value();
    let x = entry.append_argument(ty).value();
    let y = entry.append_argument(ty).value();
    let merged = join.append_argument(ty).value();
    entry.set_terminator(Terminator::Conditional {
        condition: cond,
        yes: left.edge(&[]),
        no: right.edge(&[]),
    });
    let lhs = left.append_binary(BinOp::Add, x, y);
    let rhs = right.append_binary(BinOp::Add, y, x);
    left.set_terminator(Terminator::Branch(join.edge(&[lhs.result().value()])));
    right.set_terminator(Terminator::Branch(join.edge(&[rhs.result().value()])));
    let dead_value = unreachable.append_constant(ty, Constant::Integer(&[0; 4]));
    unreachable.set_terminator(Terminator::Branch(
        join.edge(&[dead_value.result().value()]),
    ));

    let duplicate = join.append_binary(BinOp::Add, x, y);
    let flagged = join.append_binary(BinOp::Add, x, y);
    flagged.set_flags(1);
    join.set_terminator(Terminator::Return(Some(duplicate.result().value())));
    let mut f = Function::new(ctx.symbol("diamond"), ty, entry);
    for block in [left, right, join, unreachable] {
        f.append_block(block);
    }

    let mut analyses = FunctionAnalysisManager::default();
    assert!(matches!(
        GVN.run_with_analyses(&mut f, &mut analyses),
        PreservedAnalyses::Cfg
    ));
    let leader = entry.operations().next().unwrap();
    assert!([lhs, rhs].contains(&leader));
    assert_eq!(leader.block(), entry);
    assert_eq!(leader.result().value().block(), entry);
    assert!(entry.operations().eq([leader]));
    assert!(left.operations().next().is_none());
    assert!(right.operations().next().is_none());
    assert!(join.operations().eq([flagged]));
    assert!(unreachable.operations().eq([dead_value]));
    assert!(merged.use_empty());
    assert!(
        matches!(join.terminator(), Terminator::Return(Some(ret)) if ret.value() == leader.result().value())
    );
    f.verify().unwrap();
    assert!(matches!(
        GVN.run_with_analyses(&mut f, &mut analyses),
        PreservedAnalyses::All
    ));
}

#[test]
fn eliminates_join_recomputation_without_speculating_division() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let ty = ctx.i32_ty();
    let entry = ctx.create_block();
    let left = ctx.create_block();
    let right = ctx.create_block();
    let join = ctx.create_block();
    let cond = entry.append_argument(ctx.i1_ty()).value();
    let x = entry.append_argument(ty).value();
    let y = entry.append_argument(ty).value();
    let merged = join.append_argument(ty).value();
    entry.set_terminator(Terminator::Conditional {
        condition: cond,
        yes: left.edge(&[]),
        no: right.edge(&[]),
    });
    let lhs = left.append_binary(BinOp::UDiv, x, y);
    let rhs = right.append_binary(BinOp::UDiv, x, y);
    left.set_terminator(Terminator::Branch(join.edge(&[lhs.result().value()])));
    right.set_terminator(Terminator::Branch(join.edge(&[rhs.result().value()])));
    let duplicate = join.append_binary(BinOp::UDiv, x, y);
    join.set_terminator(Terminator::Return(Some(duplicate.result().value())));
    let mut f = Function::new(ctx.symbol("div"), ty, entry);
    for block in [left, right, join] {
        f.append_block(block);
    }

    GVN.run(&mut f);
    assert!(entry.operations().next().is_none());
    assert!(left.operations().eq([lhs]));
    assert!(right.operations().eq([rhs]));
    assert!(join.operations().next().is_none());
    assert!(matches!(join.terminator(), Terminator::Return(Some(ret)) if ret.value() == merged));
    f.verify().unwrap();
}

#[test]
fn numbers_parallel_edges_in_order_and_keeps_memory_operations() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let ty = ctx.i32_ty();
    let entry = ctx.create_block();
    let join = ctx.create_block();
    let cond = entry.append_argument(ctx.i1_ty()).value();
    let x = entry.append_argument(ty).value();
    let y = entry.append_argument(ty).value();
    let ptr = entry.append_argument(ctx.ptr_ty()).value();
    let first = join.append_argument(ty).value();
    let flipped = join.append_argument(ty).value();
    let same = join.append_argument(ty).value();
    entry.set_terminator(Terminator::Conditional {
        condition: cond,
        yes: join.edge(&[x, y, x]),
        no: join.edge(&[y, x, y]),
    });
    let load = join.append_load(ptr, ty, 4, false);
    let store = join.append_store(ptr, y, 4, false);
    let other_load = join.append_load(ptr, ty, 4, false);
    let prefix = join.append_binary(BinOp::Sub, first, flipped);
    let reverse = join.append_binary(BinOp::Sub, flipped, first);
    let duplicate = join.append_binary(BinOp::Sub, same, flipped);
    join.set_terminator(Terminator::Return(Some(duplicate.result().value())));
    let mut f = Function::new(ctx.symbol("parallel"), ty, entry);
    f.append_block(join);

    GVN.run(&mut f);
    assert!(
        join.operations()
            .eq([load, store, other_load, prefix, reverse])
    );
    assert!(same.use_empty());
    assert!(
        matches!(join.terminator(), Terminator::Return(Some(ret)) if ret.value() == prefix.result().value())
    );
    f.verify().unwrap();
}

#[test]
fn revisits_loop_inputs_and_keeps_varying_arguments() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let ty = ctx.i32_ty();
    let entry = ctx.create_block();
    let header = ctx.create_block();
    let body = ctx.create_block();
    let exit = ctx.create_block();
    let cond = entry.append_argument(ctx.i1_ty()).value();
    let x = entry.append_argument(ty).value();
    let initial = entry.append_binary(BinOp::Add, x, x).result().value();
    let carried = header.append_argument(ty).value();
    let stable = header.append_argument(ty).value();
    let varying = header.append_argument(ty).value();
    entry.set_terminator(Terminator::Branch(header.edge(&[initial, x, x])));
    header.set_terminator(Terminator::Conditional {
        condition: cond,
        yes: body.edge(&[]),
        no: exit.edge(&[]),
    });
    let recomputed = body.append_binary(BinOp::Add, stable, stable);
    let next = body.append_binary(BinOp::Add, varying, x);
    body.set_terminator(Terminator::Branch(header.edge(&[
        recomputed.result().value(),
        stable,
        next.result().value(),
    ])));
    let result = exit.append_binary(BinOp::Sub, carried, varying);
    exit.set_terminator(Terminator::Return(Some(result.result().value())));
    let mut f = Function::new(ctx.symbol("loop"), ty, entry);
    for block in [header, body, exit] {
        f.append_block(block);
    }

    GVN.run(&mut f);
    assert!(body.operations().eq([next]));
    assert!(
        result
            .operands()
            .map(|operand| operand.value())
            .eq([initial, varying])
    );
    assert!(carried.use_empty());
    assert!(stable.use_empty());
    f.verify().unwrap();
}

#[test]
fn sinks_a_chain_into_its_only_use_block_without_moving_division() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let ty = ctx.i32_ty();
    let entry = ctx.create_block();
    let yes = ctx.create_block();
    let no = ctx.create_block();
    let cond = entry.append_argument(ctx.i1_ty()).value();
    let x = entry.append_argument(ty).value();
    let y = entry.append_argument(ty).value();
    let a = entry.append_binary(BinOp::Add, x, y);
    let b = entry.append_binary(BinOp::Mul, a.result().value(), y);
    let divisor = yes.append_argument(ty).value();
    let q = yes.append_binary(BinOp::UDiv, b.result().value(), divisor);
    let extra = yes.append_binary(BinOp::Or, a.result().value(), q.result().value());
    entry.set_terminator(Terminator::Conditional {
        condition: cond,
        yes: yes.edge(&[y]),
        no: no.edge(&[]),
    });
    yes.set_terminator(Terminator::Return(Some(extra.result().value())));
    no.set_terminator(Terminator::Return(Some(x)));
    let mut f = Function::new(ctx.symbol("sink"), ty, entry);
    f.append_block(yes);
    f.append_block(no);

    GVN.run(&mut f);
    assert!(entry.operations().next().is_none());
    assert!(yes.operations().eq([a, b, q, extra]));
    assert!(
        a.result()
            .value()
            .uses()
            .all(|operand| operand.owner().block() == yes)
    );
    f.verify().unwrap();
}

#[test]
fn hoists_loop_invariants_and_leaves_potentially_trapping_ops_inside() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let ty = ctx.i32_ty();
    let entry = ctx.create_block();
    let header = ctx.create_block();
    let body = ctx.create_block();
    let exit = ctx.create_block();
    let cond = entry.append_argument(ctx.i1_ty()).value();
    let x = entry.append_argument(ty).value();
    let y = entry.append_argument(ty).value();
    let carried = header.append_argument(ty).value();
    entry.set_terminator(Terminator::Branch(header.edge(&[x])));
    header.set_terminator(Terminator::Conditional {
        condition: cond,
        yes: body.edge(&[]),
        no: exit.edge(&[]),
    });
    let sum = body.append_binary(BinOp::Add, x, y);
    let product = body.append_binary(BinOp::Mul, sum.result().value(), y);
    let division = body.append_binary(BinOp::SDiv, product.result().value(), y);
    let step = body.append_binary(BinOp::Add, carried, division.result().value());
    body.set_terminator(Terminator::Branch(header.edge(&[step.result().value()])));
    exit.set_terminator(Terminator::Return(Some(carried)));
    let mut f = Function::new(ctx.symbol("hoist"), ty, entry);
    for block in [header, body, exit] {
        f.append_block(block);
    }

    let mut manager = crate::pass::PassManager::default();
    manager.add(GVN);
    manager.run(&mut f);
    assert!(entry.operations().eq([sum, product]));
    assert!(header.operations().next().is_none());
    assert!(body.operations().eq([division, step]));
    f.verify().unwrap();
}

#[test]
fn mutually_recursive_arguments_require_equal_initial_values() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let ty = ctx.i32_ty();
    let entry = ctx.create_block();
    let header = ctx.create_block();
    let exit = ctx.create_block();
    let cond = entry.append_argument(ctx.i1_ty()).value();
    let x = entry.append_argument(ty).value();
    let y = entry.append_argument(ty).value();
    let [a, b, c, d] = std::array::from_fn(|_| header.append_argument(ty).value());
    entry.set_terminator(Terminator::Branch(header.edge(&[x, x, x, y])));
    header.set_terminator(Terminator::Conditional {
        condition: cond,
        yes: header.edge(&[b, a, d, c]),
        no: exit.edge(&[]),
    });
    let diff = exit.append_binary(BinOp::Sub, c, d);
    exit.set_terminator(Terminator::Return(Some(diff.result().value())));
    let mut f = Function::new(ctx.symbol("swap"), ty, entry);
    f.append_block(header);
    f.append_block(exit);

    GVN.run(&mut f);
    assert!(a.use_empty() && b.use_empty());
    assert!(diff.operands().map(|operand| operand.value()).eq([c, d]));
    f.verify().unwrap();
}
