use std::collections::{HashMap, HashSet};
use vanad_ir::{
    BinOp, BlockRef, Constant, Function, IntPredicate, Op, OpKind, Terminator, Value, ValueDef,
    analysis::{ControlFlowGraph, FunctionAnalysisManager, PreservedAnalyses},
    pass::FunctionPass,
};

fn removable(op: Op<'_>) -> bool {
    op.is_cse_candidate()
        || matches!(
            op.kind(),
            OpKind::Alloca { .. }
                | OpKind::Load {
                    volatile: false,
                    ..
                }
                | OpKind::Freeze
        )
}

pub struct DeadCode;

impl FunctionPass for DeadCode {
    fn run_with_analyses<'c>(
        &mut self,
        function: &mut Function<'c>,
        analyses: &mut FunctionAnalysisManager<'c>,
    ) -> PreservedAnalyses {
        let entry = function.entry();
        let graph = analyses.cfg(function).graph(function);
        let mut live = HashSet::new();
        let mut work = Vec::new();
        for &block in function.blocks() {
            match block.terminator() {
                Terminator::Return(Some(value))
                | Terminator::Conditional {
                    condition: value, ..
                }
                | Terminator::Switch { value, .. } => work.push(value.value()),
                _ => {}
            }
            work.extend(
                block
                    .operations()
                    .filter(|&op| !removable(op))
                    .map(|op| op.result().value()),
            );
        }
        while let Some(value) = work.pop() {
            if !live.insert(value) {
                continue;
            }
            match value.def() {
                ValueDef::Result(result) => {
                    work.extend(result.owner().operands().map(|arg| arg.value()))
                }
                ValueDef::Argument(arg) if arg.block() != entry => {
                    work.extend(graph.incoming_values(arg).map(|(_, input)| input));
                }
                ValueDef::Argument(_) => {}
            }
        }

        // An unused block argument need not retain its incoming values, including
        let mut undefs = HashMap::new();
        for &block in function.blocks() {
            let term = block.terminator();
            for edge in (0..).map_while(|index| term.successor(index)) {
                for (arg, input) in edge.destination.arguments().zip(edge.arguments) {
                    if !live.contains(&arg.value())
                        && input.value().get_defining_op().is_none_or(|op| {
                            !matches!(op.kind(), OpKind::Constant(Constant::Undef))
                        })
                    {
                        let undef = *undefs.entry(arg.ty()).or_insert_with(|| {
                            entry
                                .append_constant(arg.ty(), Constant::Undef)
                                .result()
                                .value()
                        });
                        input.set(undef);
                    }
                }
            }
        }

        let mut queued = HashSet::new();
        let mut dead = |op: Op<'c>| {
            !live.contains(&op.result().value())
                && op.result().value().use_empty()
                && queued.insert(op)
        };
        let mut erase: Vec<_> = function
            .blocks()
            .iter()
            .flat_map(|block| block.operations())
            .filter(|&op| dead(op))
            .collect();
        let changed = !erase.is_empty() || !undefs.is_empty();
        while let Some(op) = erase.pop() {
            op.erase();
            // Erase detaches uses. Operand records remain available in the arena.
            erase.extend(
                op.operands()
                    .filter_map(|arg| arg.value().get_defining_op())
                    .filter(|&op| dead(op)),
            );
        }
        if changed {
            PreservedAnalyses::Cfg
        } else {
            PreservedAnalyses::All
        }
    }
}

pub struct RemoveDeadLoops;

fn loop_exit<'c>(
    cfg: &ControlFlowGraph<'c>,
    header: BlockRef<'c>,
) -> Option<(BlockRef<'c>, BlockRef<'c>)> {
    let Terminator::Conditional { condition, yes, no } = header.terminator() else {
        return None;
    };
    let (body, exit) = (yes.destination, no.destination);
    let inside = |block| block == header || block == body;
    if body == header || inside(exit) || !no.arguments.is_empty() {
        return None;
    }
    let Terminator::Branch(back) = body.terminator() else {
        return None;
    };
    if back.destination != header || cfg.incoming_edges(body).len() != 1 {
        return None;
    }
    let incoming = cfg.incoming_edges(header);
    if incoming.len() != 2 {
        return None;
    }
    let preheader = incoming.iter().find(|edge| edge.source != body)?.source;
    if !matches!(preheader.terminator(), Terminator::Branch(edge) if edge.destination == header) {
        return None;
    }

    // A signed increasing induction variable reaches its invariant bound before
    // wrapping when it starts below the bound and the increment is exactly one.
    let compare = condition.value().get_defining_op()?;
    let mut operands = compare.operands().map(|arg| arg.value());
    let lhs = operands.next()?;
    let rhs = operands.next()?;
    let (index, bound) = match compare.kind() {
        OpKind::ICmp(IntPredicate::Slt) => (lhs, rhs),
        OpKind::ICmp(IntPredicate::Sgt) => (rhs, lhs),
        _ => return None,
    };
    let ValueDef::Argument(index_arg) = index.def() else {
        return None;
    };
    if index_arg.block() != header || (inside(bound.block()) && integer(bound).is_none()) {
        return None;
    }
    let step = back.arguments[index_arg.index()]
        .value()
        .get_defining_op()?;
    if step.kind() != OpKind::Binary(BinOp::Add) {
        return None;
    }
    let mut operands = step.operands().map(|arg| arg.value());
    let lhs = operands.next()?;
    let rhs = operands.next()?;
    let increment = if lhs == index {
        rhs
    } else if rhs == index {
        lhs
    } else {
        return None;
    };
    if !matches!(integer(increment)?, [1, rest @ ..] if rest.iter().all(|&byte| byte == 0)) {
        return None;
    }

    let used_in_loop = |value: Value<'c>| value.uses().all(|arg| inside(arg.owner().block()));
    for block in [header, body] {
        if !block
            .operations()
            .all(|op| removable(op) && used_in_loop(op.result().value()))
            || !block.arguments().all(|arg| used_in_loop(arg.value()))
        {
            return None;
        }
    }
    Some((preheader, exit))
}

fn integer<'c>(value: Value<'c>) -> Option<&'c [u8]> {
    match value.get_defining_op()?.kind() {
        OpKind::Constant(Constant::Integer(bytes)) => Some(bytes),
        _ => None,
    }
}

impl FunctionPass for RemoveDeadLoops {
    fn run_with_analyses<'c>(
        &mut self,
        function: &mut Function<'c>,
        analyses: &mut FunctionAnalysisManager<'c>,
    ) -> PreservedAnalyses {
        let cfg = analyses.cfg(function);
        let exits: Vec<_> = function
            .blocks()
            .iter()
            .filter_map(|&header| loop_exit(cfg, header))
            .collect();
        for &(preheader, exit) in &exits {
            preheader.set_terminator(Terminator::Branch(exit.edge(&[])));
        }
        if exits.is_empty() {
            PreservedAnalyses::All
        } else {
            PreservedAnalyses::None
        }
    }
}
