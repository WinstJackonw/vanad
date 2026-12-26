//! Scalar SSAPRE (Chow et al.). Expression phis live only in the occurrence
//! graph until Finalize selects them for materialization as block arguments.
use crate::{
    BlockRef, Function, Op, Terminator, Type, Value, ValueDef,
    analysis::{
        ControlFlowGraph, DominanceFrontier, DominatorTree, FunctionAnalysisManager, FunctionPass,
        IncomingEdge, PreservedAnalyses,
    },
    ir::equivalence::OperationSignature,
};
use hashbrown::{HashMap, HashSet};

pub struct SSAPRE;

fn scalar(v: Value<'_>) -> bool {
    matches!(
        v.ty().as_type(),
        Type::Integer(_) | Type::Pointer(_) | Type::Float | Type::Double
    )
}

fn scalar_op(op: Op<'_>) -> bool {
    scalar(op.result().value()) && op.operands().all(|a| scalar(a.value()))
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Expr<'c>(OperationSignature<'c>, Vec<Value<'c>>);

impl<'c> Expr<'c> {
    fn new(op: Op<'c>, mut args: Vec<Value<'c>>) -> Self {
        if op.is_commutative() && args.len() == 2 && args[0].identity() > args[1].identity() {
            args.swap(0, 1);
        }
        Self(op.into(), args)
    }

    fn translate(&self, op: Op<'c>, block: BlockRef<'c>, edge: IncomingEdge<'c>) -> Self {
        let term = edge.source.terminator();
        let args = term
            .successor(edge.successor_index as usize)
            .unwrap()
            .arguments;
        Self::new(
            op,
            self.1
                .iter()
                .map(|&v| match v.def() {
                    ValueDef::Argument(a) if a.block() == block => args[a.index()].value(),
                    _ => v,
                })
                .collect(),
        )
    }
}

#[derive(Clone, Copy)]
enum Def<'c> {
    Real(Op<'c>),
    Phi(usize),
}

struct Input<'c> {
    edge: IncomingEdge<'c>,
    expr: Expr<'c>,
    def: Option<Def<'c>>,
}

struct Phi<'c> {
    block: BlockRef<'c>,
    op: Op<'c>,
    inputs: Vec<Input<'c>>,
    users: Vec<usize>,
    down_safe: bool,
    can_be_avail: bool,
    later: bool,
}

impl Phi<'_> {
    fn will_be_avail(&self) -> bool {
        self.can_be_avail && !self.later
    }
}

#[derive(Default)]
struct Graph<'c> {
    phis: Vec<Phi<'c>>,
    reals: Vec<(Op<'c>, usize)>,
}

impl<'c> Graph<'c> {
    fn build(
        cfg: &ControlFlowGraph<'c>,
        dom: &DominatorTree<'c>,
        df: &DominanceFrontier<'c>,
    ) -> Self {
        let mut graph = Self::default();
        let mut real = HashMap::<_, Vec<_>>::new();
        let mut work = Vec::new();
        for &b in dom.reverse_post_order() {
            for op in b.operations() {
                if !op.is_cse_candidate() || op.is_constant_like() || !scalar_op(op) {
                    continue;
                }
                let expr = Expr::new(op, op.operands().map(|a| a.value()).collect());
                real.entry(b).or_default().push((expr.clone(), op));
                work.push((Some(b), expr, op));
            }
        }

        // PhiInsertion. Exact operand versions partition the IDF worklist.
        // A translated expression can have no real occurrences of its own:
        // recursively seed its operand-phi sites as well.
        let mut sites = HashMap::<_, Vec<_>>::new();
        let mut placed = HashSet::new();
        let mut expanded = HashSet::new();
        while let Some((b, expr, op)) = work.pop() {
            if !expanded.insert((b, expr.clone())) {
                continue;
            }
            let args = expr.1.iter().filter_map(|v| match v.def() {
                ValueDef::Argument(a) => Some(a.block()),
                _ => None,
            });
            for join in b
                .into_iter()
                .flat_map(|block| df.frontier(block).iter().copied())
                .chain(args)
            {
                if join == dom.root()
                    || !expr.1.iter().all(|v| {
                        dom.strictly_dominates(v.block(), join)
                            || (v.block() == join && matches!(v.def(), ValueDef::Argument(_)))
                    })
                    || !placed.insert((join, expr.clone()))
                {
                    continue;
                }
                let id = graph.phis.len();
                sites.entry(join).or_default().push((expr.clone(), id));
                work.push((Some(join), expr.clone(), op));
                let mut inputs = Vec::new();
                for &edge in cfg.incoming_edges(join) {
                    let translated = expr.translate(op, join, edge);
                    if translated != expr && dom.is_reachable(edge.source) {
                        // An edge use seeds operand phis, never a new IDF definition.
                        work.push((None, translated.clone(), op));
                    }
                    inputs.push(Input {
                        edge,
                        expr: translated,
                        def: None,
                    });
                }
                graph.phis.push(Phi {
                    block: join,
                    op,
                    inputs,
                    users: vec![],
                    down_safe: false,
                    can_be_avail: true,
                    later: true,
                });
            }
        }

        // Rename in dominator order. Edge occurrences read the environment
        // at the end of their source, including real uses on loop backedges.
        let mut outgoing = HashMap::<_, Vec<_>>::new();
        for (id, phi) in graph.phis.iter().enumerate() {
            for (i, input) in phi.inputs.iter().enumerate() {
                outgoing.entry(input.edge.source).or_default().push((id, i));
            }
        }
        let mut env = HashMap::new();
        let mut undo = Vec::new();
        let mut stack = vec![(dom.root(), 0)];
        while let Some((b, mark)) = stack.pop() {
            while undo.len() > mark {
                let (key, old) = undo.pop().unwrap();
                if let Some(def) = old {
                    env.insert(key, def);
                } else {
                    env.remove(&key);
                }
            }
            for (key, id) in sites.remove(&b).unwrap_or_default() {
                let old = env.insert(key.clone(), Def::Phi(id));
                undo.push((key, old));
            }
            for (key, op) in real.remove(&b).unwrap_or_default() {
                let old = env.insert(key.clone(), Def::Real(op));
                if let Some(Def::Phi(id)) = old {
                    graph.reals.push((op, id));
                }
                undo.push((key, old));
            }
            for (id, i) in outgoing.remove(&b).unwrap_or_default() {
                let input = &mut graph.phis[id].inputs[i];
                input.def = env.get(&input.expr).copied();
                if let Some(Def::Phi(src)) = input.def {
                    graph.phis[src].users.push(id);
                }
            }
            stack.extend(dom.children(b).map(|child| (child, undo.len())));
        }
        graph
    }

    // DownSafety as a backward must analysis between occurrences. A real
    // use covers its block; a safe phi covers only its own incoming edges.
    // Cycles without a real use cannot prove themselves safe.
    fn down_safety(&mut self, cfg: &ControlFlowGraph<'c>) {
        let mut work = Vec::new();
        for &(op, id) in &self.reals {
            work.push((id, op.block(), None));
        }
        let mut covered = HashSet::new();
        let mut seen_edges = HashSet::new();
        let mut counts = HashMap::new();
        while let Some((id, b, edge)) = work.pop() {
            if let Some(index) = edge {
                if !seen_edges.insert((id, b, index)) {
                    continue;
                }
                let n = counts.entry((id, b)).or_insert(0usize);
                *n += 1;
                if b.terminator().successor(*n).is_some() {
                    continue;
                }
            }
            if !covered.insert((id, b)) {
                continue;
            }
            let phi = &mut self.phis[id];
            if b == phi.block {
                phi.down_safe = true;
                for input in &phi.inputs {
                    if let Some(Def::Phi(src)) = input.def {
                        work.push((src, input.edge.source, Some(input.edge.successor_index)));
                    }
                }
            } else {
                work.extend(
                    cfg.incoming_edges(b)
                        .iter()
                        .map(|e| (id, e.source, Some(e.successor_index))),
                );
            }
        }
    }

    fn availability(&mut self, dom: &DominatorTree<'c>) {
        // CanBeAvail: a missing operand requires a legal insertion. Propagate
        // failure only across phi links without an intervening real use.
        let mut work = Vec::new();
        for (id, p) in self.phis.iter_mut().enumerate() {
            if p.inputs.iter().any(|i| {
                !dom.is_reachable(i.edge.source)
                    || (i.def.is_none() && !(p.down_safe && super::gvn::can_move(p.op)))
            }) {
                p.can_be_avail = false;
                work.push(id);
            }
        }
        self.propagate_unavailable(&mut work);
        // Later: a real operand prevents postponement, as do its transitive
        // phi users. In particular, an all-missing phi never causes motion.
        for (id, p) in self.phis.iter_mut().enumerate() {
            if p.can_be_avail && p.inputs.iter().any(|i| matches!(i.def, Some(Def::Real(_)))) {
                p.later = false;
                work.push(id);
            }
        }
        while let Some(id) = work.pop() {
            for i in 0..self.phis[id].users.len() {
                let user = self.phis[id].users[i];
                let p = &mut self.phis[user];
                if p.can_be_avail && p.later {
                    p.later = false;
                    work.push(user);
                }
            }
        }
        // Different operand translations can share a reaching expression.
        // If Later postpones it, recheck users that cannot insert on that edge.
        work.extend(
            self.phis
                .iter()
                .enumerate()
                .filter_map(|(id, p)| (p.can_be_avail && p.later).then_some(id)),
        );
        self.propagate_unavailable(&mut work);
    }

    fn propagate_unavailable(&mut self, work: &mut Vec<usize>) {
        while let Some(id) = work.pop() {
            for i in 0..self.phis[id].users.len() {
                let user = self.phis[id].users[i];
                let p = &mut self.phis[user];
                if p.can_be_avail && !(p.down_safe && super::gvn::can_move(p.op)) {
                    p.can_be_avail = false;
                    work.push(user);
                }
            }
        }
    }

    fn finish(self, f: &mut Function<'c>) -> PreservedAnalyses {
        // Finalize. Mark only phis reachable from actual reloads.
        let mut reloads = Vec::new();
        let mut work = Vec::new();
        for (op, id) in self.reals {
            if self.phis[id].will_be_avail() && !op.result().value().use_empty() {
                work.push(id);
                reloads.push((op, id));
            }
        }
        if reloads.is_empty() {
            return PreservedAnalyses::All;
        }
        let mut needed = vec![false; self.phis.len()];
        while let Some(id) = work.pop() {
            if std::mem::replace(&mut needed[id], true) {
                continue;
            }
            for input in &self.phis[id].inputs {
                if let Some(Def::Phi(src)) = input.def {
                    if self.phis[src].will_be_avail() {
                        work.push(src);
                    }
                }
            }
        }

        // CodeMotion. Allocate every result before wiring cyclic operands.
        let mut values = HashMap::new();
        let mut edits = HashMap::<_, HashMap<_, Vec<_>>>::new();
        for (id, p) in self.phis.iter().enumerate() {
            if !needed[id] {
                continue;
            }
            values.insert(
                id,
                p.block.append_argument(p.op.result().value().ty()).value(),
            );
            for input in &p.inputs {
                edits
                    .entry(input.edge.source)
                    .or_default()
                    .entry(input.edge.successor_index as usize)
                    .or_default()
                    .push((p, input));
            }
        }
        let resolve = |def| match def {
            Def::Real(op) => Some(op.result().value()),
            Def::Phi(id) => values.get(&id).copied(),
        };
        let mut preserved = PreservedAnalyses::Cfg;
        // Stable block order also fixes the order of newly split blocks.
        let preds: Vec<_> = f
            .blocks()
            .iter()
            .copied()
            .filter(|b| edits.contains_key(b))
            .collect();
        for pred in preds {
            let mut edges = edits.remove(&pred).unwrap();
            let branching = pred.terminator().successor(1).is_some();
            let mut index = 0;
            super::rewrite_successors(pred, |old| {
                let changes = edges.remove(&index).unwrap_or_default();
                index += 1;
                let mut args: Vec<_> = old.arguments.iter().map(|a| a.value()).collect();
                let mut target = pred;
                for (p, input) in changes {
                    let value = input.def.and_then(resolve).unwrap_or_else(|| {
                        debug_assert!(p.down_safe && super::gvn::can_move(p.op));
                        if branching && target == pred {
                            target = f.context().create_block();
                            f.append_block(target);
                            preserved = PreservedAnalyses::None;
                        }
                        let copy =
                            target.append(p.op.kind(), p.op.result().value().ty(), &input.expr.1);
                        copy.copy_attributes_from(p.op);
                        copy.result().value()
                    });
                    args.push(value);
                }
                let edge = old.destination.edge(&args);
                if target == pred {
                    edge
                } else {
                    target.set_terminator(Terminator::Branch(edge));
                    target.edge(&[])
                }
            });
        }
        for (op, id) in reloads {
            op.result().value().replace_all_uses_with(values[&id]);
            op.erase();
        }
        preserved
    }
}

impl FunctionPass for SSAPRE {
    fn run_with_analyses<'c>(
        &mut self,
        f: &mut Function<'c>,
        analyses: &mut FunctionAnalysisManager<'c>,
    ) -> PreservedAnalyses {
        // Eliminate dominating real definitions first, including cascaded
        // scalar CSE. This also avoids trivial loop phis for invariants.
        let cse = super::Cse::run_filtered(f, analyses, scalar_op);
        let cfg = analyses.cfg(f);
        let dom = analyses.dominator_tree(f);
        let mut graph = Graph::build(cfg, dom, analyses.dominance_frontier(f));
        graph.down_safety(cfg);
        graph.availability(dom);
        match graph.finish(f) {
            PreservedAnalyses::All => cse,
            change => change,
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinOp, Context, Terminator};
    use pin_init::PtrPinWith;

    #[test]
    fn translates_arguments_and_only_inserts_safe_operations() {
        for kind in [BinOp::Add, BinOp::UDiv] {
            let ctx = Box::pin_with(Context::new()).unwrap();
            let ty = ctx.i32_ty();
            let [entry, left, right, join] = std::array::from_fn(|_| ctx.create_block());
            let cond = entry.append_argument(ctx.i1_ty()).value();
            let [x, y, z] = std::array::from_fn(|_| entry.append_argument(ty).value());
            let a = join.append_argument(ty).value();
            entry.set_terminator(Terminator::Conditional {
                condition: cond,
                yes: left.edge(&[]),
                no: right.edge(&[]),
            });
            let lhs = left.append_binary(kind, x, y);
            left.set_terminator(Terminator::Branch(join.edge(&[x])));
            right.set_terminator(Terminator::Branch(join.edge(&[z])));
            let op = join.append_binary(kind, a, y);
            join.set_terminator(Terminator::Return(Some(op.result().value())));
            let mut f = Function::new(ctx.symbol("pre"), ty, entry);
            for block in [left, right, join] {
                f.append_block(block);
            }
            let mut analyses = FunctionAnalysisManager::default();
            let change = SSAPRE.run_with_analyses(&mut f, &mut analyses);
            f.verify().unwrap();
            if kind == BinOp::Add {
                assert!(matches!(change, PreservedAnalyses::Cfg));
                assert!(join.operations().next().is_none());
                assert_eq!(
                    left.terminator().successor(0).unwrap().arguments[1].value(),
                    lhs.result().value()
                );
                assert!(
                    right
                        .operations()
                        .next()
                        .unwrap()
                        .operands()
                        .map(|o| o.value())
                        .eq([z, y])
                );
            } else {
                assert!(matches!(change, PreservedAnalyses::All));
                assert!(join.operations().eq([op]));
                assert!(right.operations().next().is_none());
            }
            assert!(matches!(
                SSAPRE.run_with_analyses(&mut f, &mut analyses),
                PreservedAnalyses::All
            ));
        }
    }

    #[test]
    fn carries_invariant_on_backedge() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let ty = ctx.i32_ty();
        let [entry, header, exit] = std::array::from_fn(|_| ctx.create_block());
        let cond = entry.append_argument(ctx.i1_ty()).value();
        let x = entry.append_argument(ty).value();
        entry.set_terminator(Terminator::Branch(header.edge(&[])));
        let op = header.append_binary(BinOp::Mul, x, x);
        header.set_terminator(Terminator::Conditional {
            condition: cond,
            yes: header.edge(&[]),
            no: exit.edge(&[]),
        });
        exit.set_terminator(Terminator::Return(Some(op.result().value())));
        let mut f = Function::new(ctx.symbol("loop"), ty, entry);
        f.append_block(header);
        f.append_block(exit);
        SSAPRE.run_with_analyses(&mut f, &mut FunctionAnalysisManager::default());
        f.verify().unwrap();
        assert_eq!(entry.operations().count(), 1);
        assert_eq!(header.operations().count(), 0);
        assert_eq!(
            header.terminator().successor(0).unwrap().arguments[0].value(),
            header.arguments().next().unwrap().value()
        );
    }

    #[test]
    fn parallel_edges_keep_distinct_values() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let ty = ctx.i32_ty();
        let [entry, join] = std::array::from_fn(|_| ctx.create_block());
        let cond = entry.append_argument(ctx.i1_ty()).value();
        let [x, y, z] = std::array::from_fn(|_| entry.append_argument(ty).value());
        let a = join.append_argument(ty).value();
        let first = entry.append_binary(BinOp::Add, y, x).result().value();
        let second = entry.append_binary(BinOp::Add, z, y).result().value();
        entry.set_terminator(Terminator::Conditional {
            condition: cond,
            yes: join.edge(&[x]),
            no: join.edge(&[z]),
        });
        let op = join.append_binary(BinOp::Add, a, y);
        join.set_terminator(Terminator::Return(Some(op.result().value())));
        let mut f = Function::new(ctx.symbol("parallel"), ty, entry);
        f.append_block(join);
        SSAPRE.run_with_analyses(&mut f, &mut FunctionAnalysisManager::default());
        f.verify().unwrap();
        assert!(
            entry
                .terminator()
                .successor_edges()
                .map(|edge| edge.arguments[1].value())
                .eq([first, second])
        );
        assert_eq!(join.operations().count(), 0);
    }
    #[test]
    fn places_phi_at_empty_join_only_when_down_safe() {
        for bypass in [false, true] {
            let ctx = Box::pin_with(Context::new()).unwrap();
            let ty = ctx.i32_ty();
            let [entry, left, right, mid, a, b, end] = std::array::from_fn(|_| ctx.create_block());
            let cond = entry.append_argument(ctx.i1_ty()).value();
            let x = entry.append_argument(ty).value();
            entry.set_terminator(Terminator::Conditional {
                condition: cond,
                yes: left.edge(&[]),
                no: right.edge(&[]),
            });
            left.append_binary(BinOp::Mul, x, x);
            left.set_terminator(Terminator::Branch(mid.edge(&[])));
            right.set_terminator(Terminator::Branch(mid.edge(&[])));
            mid.set_terminator(Terminator::Conditional {
                condition: cond,
                yes: a.edge(&[]),
                no: b.edge(&[]),
            });
            a.set_terminator(Terminator::Branch(end.edge(&[])));
            b.set_terminator(if bypass {
                Terminator::Return(Some(x))
            } else {
                Terminator::Branch(end.edge(&[]))
            });
            let op = end.append_binary(BinOp::Mul, x, x);
            end.set_terminator(Terminator::Return(Some(op.result().value())));
            let mut f = Function::new(ctx.symbol("global"), ty, entry);
            for block in [left, right, mid, a, b, end] {
                f.append_block(block);
            }
            SSAPRE.run(&mut f);
            f.verify().unwrap();
            assert_eq!(mid.arguments().count(), usize::from(!bypass));
            assert_eq!(right.operations().count(), usize::from(!bypass));
            assert_eq!(end.operations().count(), usize::from(bypass));
        }
    }

    #[test]
    fn splits_only_missing_parallel_edge_and_preserves_arguments() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let ty = ctx.i32_ty();
        let [entry, join] = std::array::from_fn(|_| ctx.create_block());
        let cond = entry.append_argument(ctx.i1_ty()).value();
        let [x, y, z] = std::array::from_fn(|_| entry.append_argument(ty).value());
        let a = join.append_argument(ty).value();
        for kind in [BinOp::Add, BinOp::Mul] {
            entry.append_binary(kind, x, y);
        }
        entry.set_terminator(Terminator::Conditional {
            condition: cond,
            yes: join.edge(&[x]),
            no: join.edge(&[z]),
        });
        let add = join.append_binary(BinOp::Add, a, y).result().value();
        let mul = join.append_binary(BinOp::Mul, a, y).result().value();
        let result = join.append_binary(BinOp::Sub, add, mul);
        join.set_terminator(Terminator::Return(Some(result.result().value())));
        let mut f = Function::new(ctx.symbol("split"), ty, entry);
        f.append_block(join);
        let mut analyses = FunctionAnalysisManager::default();
        let change = SSAPRE.run_with_analyses(&mut f, &mut analyses);
        assert!(matches!(change, PreservedAnalyses::None));
        analyses.invalidate(change);
        f.verify().unwrap();
        let split = entry.terminator().successor(1).unwrap().destination;
        assert_eq!(f.blocks().len(), 3);
        assert_eq!(split.operations().count(), 2);
        assert_eq!(join.operations().count(), 1);
        assert_eq!(join.arguments().count(), 3);
        assert_eq!(
            split.terminator().successor(0).unwrap().arguments[0].value(),
            z
        );
        assert!(matches!(
            SSAPRE.run_with_analyses(&mut f, &mut analyses),
            PreservedAnalyses::All
        ));
    }

    #[test]
    fn translates_through_two_phi_levels() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let ty = ctx.i32_ty();
        let [entry, branch, left, right, mid, other, end] =
            std::array::from_fn(|_| ctx.create_block());
        let cond = entry.append_argument(ctx.i1_ty()).value();
        let [x, y, z] = std::array::from_fn(|_| entry.append_argument(ty).value());
        let a = mid.append_argument(ty).value();
        let b = end.append_argument(ty).value();
        entry.set_terminator(Terminator::Conditional {
            condition: cond,
            yes: branch.edge(&[]),
            no: other.edge(&[]),
        });
        branch.set_terminator(Terminator::Conditional {
            condition: cond,
            yes: left.edge(&[]),
            no: right.edge(&[]),
        });
        left.append_binary(BinOp::Sub, x, y);
        left.set_terminator(Terminator::Branch(mid.edge(&[x])));
        right.set_terminator(Terminator::Branch(mid.edge(&[z])));
        mid.set_terminator(Terminator::Branch(end.edge(&[a])));
        other.set_terminator(Terminator::Branch(end.edge(&[y])));
        let result = end.append_binary(BinOp::Sub, b, y);
        end.set_terminator(Terminator::Return(Some(result.result().value())));
        let mut f = Function::new(ctx.symbol("nested"), ty, entry);
        for block in [branch, left, right, mid, other, end] {
            f.append_block(block);
        }
        SSAPRE.run(&mut f);
        f.verify().unwrap();
        assert_eq!(mid.arguments().count(), 2);
        assert_eq!(end.arguments().count(), 2);
        assert_eq!(end.operations().count(), 0);
        assert!(
            right
                .operations()
                .next()
                .unwrap()
                .operands()
                .map(|o| o.value())
                .eq([z, y])
        );
        assert!(
            other
                .operations()
                .next()
                .unwrap()
                .operands()
                .map(|o| o.value())
                .eq([y, y])
        );
    }

    #[test]
    fn dominating_real_needs_no_loop_phi() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let ty = ctx.i32_ty();
        let [entry, header, exit] = std::array::from_fn(|_| ctx.create_block());
        let cond = entry.append_argument(ctx.i1_ty()).value();
        let x = entry.append_argument(ty).value();
        let leader = entry.append_binary(BinOp::Mul, x, x);
        entry.set_terminator(Terminator::Branch(header.edge(&[])));
        let op = header.append_binary(BinOp::Mul, x, x);
        header.set_terminator(Terminator::Conditional {
            condition: cond,
            yes: header.edge(&[]),
            no: exit.edge(&[]),
        });
        exit.set_terminator(Terminator::Return(Some(op.result().value())));
        let mut f = Function::new(ctx.symbol("dominating"), ty, entry);
        f.append_block(header);
        f.append_block(exit);
        SSAPRE.run(&mut f);
        f.verify().unwrap();
        assert_eq!(header.arguments().count(), 0);
        assert_eq!(header.operations().count(), 0);
        assert!(!leader.result().value().use_empty());
    }

    #[test]
    fn iterates_frontiers_and_postpones_all_missing_inputs() {
        for first_available in [true, false] {
            let ctx = Box::pin_with(Context::new()).unwrap();
            let ty = ctx.i32_ty();
            let [entry, branch, left, right, mid, other, end] =
                std::array::from_fn(|_| ctx.create_block());
            let cond = entry.append_argument(ctx.i1_ty()).value();
            let x = entry.append_argument(ty).value();
            entry.set_terminator(Terminator::Conditional {
                condition: cond,
                yes: branch.edge(&[]),
                no: other.edge(&[]),
            });
            branch.set_terminator(Terminator::Conditional {
                condition: cond,
                yes: left.edge(&[]),
                no: right.edge(&[]),
            });
            if first_available {
                left.append_binary(BinOp::Mul, x, x);
            } else {
                other.append_binary(BinOp::Mul, x, x);
            }
            for block in [left, right] {
                block.set_terminator(Terminator::Branch(mid.edge(&[])));
            }
            for block in [mid, other] {
                block.set_terminator(Terminator::Branch(end.edge(&[])));
            }
            let op = end.append_binary(BinOp::Mul, x, x);
            end.set_terminator(Terminator::Return(Some(op.result().value())));
            let mut f = Function::new(ctx.symbol("idf"), ty, entry);
            for block in [branch, left, right, mid, other, end] {
                f.append_block(block);
            }
            SSAPRE.run(&mut f);
            f.verify().unwrap();
            assert_eq!(mid.arguments().count(), usize::from(first_available));
            assert_eq!(right.operations().count(), usize::from(first_available));
            assert_eq!(mid.operations().count(), usize::from(!first_available));
            assert_eq!(end.arguments().count(), 1);
            assert_eq!(end.operations().count(), 0);
        }
    }
}
