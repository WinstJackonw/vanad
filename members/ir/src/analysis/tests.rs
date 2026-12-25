use super::{
    ControlFlowGraph, DominanceFrontier, DominatorTree, FunctionAnalysisManager, PreservedAnalyses,
};
use crate::{BlockRef, Context, Function, Terminator};
use pin_init::PtrPinWith;

fn diamond<'c>(ctx: &'c Context) -> (Function<'c>, [BlockRef<'c>; 5]) {
    let entry = ctx.create_block();
    let left = ctx.create_block();
    let right = ctx.create_block();
    let join = ctx.create_block();
    let dead = ctx.create_block();
    let condition = entry.append_argument(ctx.i1_ty()).value();
    entry.set_terminator(Terminator::Conditional {
        condition,
        yes: left.edge(&[]),
        no: right.edge(&[]),
    });
    left.set_terminator(Terminator::Branch(join.edge(&[])));
    right.set_terminator(Terminator::Branch(join.edge(&[])));
    join.set_terminator(Terminator::Return(None));
    dead.set_terminator(Terminator::Return(None));
    let mut f = Function::new(ctx.symbol("diamond"), ctx.void_ty(), entry);
    for block in [left, right, join, dead] {
        f.append_block(block);
    }
    (f, [entry, left, right, join, dead])
}

fn loop_cfg<'c>(ctx: &'c Context) -> (Function<'c>, [BlockRef<'c>; 4]) {
    let entry = ctx.create_block();
    let header = ctx.create_block();
    let body = ctx.create_block();
    let exit = ctx.create_block();
    let condition = entry.append_argument(ctx.i1_ty()).value();
    entry.set_terminator(Terminator::Branch(header.edge(&[])));
    header.set_terminator(Terminator::Conditional {
        condition,
        yes: body.edge(&[]),
        no: exit.edge(&[]),
    });
    body.set_terminator(Terminator::Branch(header.edge(&[])));
    exit.set_terminator(Terminator::Return(None));
    let mut f = Function::new(ctx.symbol("loop"), ctx.void_ty(), entry);
    for block in [header, exit, body] {
        f.append_block(block);
    }
    (f, [entry, header, body, exit])
}

#[test]
fn dominator_tree_queries_diamond_and_unreachable() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let (f, [entry, left, right, join, dead]) = diamond(&ctx);
    f.verify().unwrap();
    let cfg = ControlFlowGraph::new(&f);
    let dom = DominatorTree::new(&f, &cfg);

    assert_eq!(dom.root(), entry);
    assert_eq!(dom.reverse_post_order()[0], entry);
    assert_eq!(dom.reverse_post_order().len(), 4);
    for block in [entry, left, right, join] {
        assert!(dom.is_reachable(block));
    }
    assert!(!dom.is_reachable(dead));

    assert_eq!(dom.immediate_dominator(entry), None);
    assert_eq!(dom.immediate_dominator(dead), None);
    assert_eq!(dom.immediate_dominator(left), Some(entry));
    assert_eq!(dom.immediate_dominator(right), Some(entry));
    assert_eq!(dom.immediate_dominator(join), Some(entry));

    let children: Vec<_> = dom.children(entry).collect();
    assert_eq!(children.len(), 3);
    for block in [left, right, join] {
        assert!(children.contains(&block));
        assert!(dom.children(block).next().is_none());
    }
    assert!(dom.children(dead).next().is_none());

    for block in [entry, left, right, join] {
        assert!(dom.dominates(entry, block));
        assert!(dom.dominates(block, block));
        assert!(!dom.dominates(block, dead));
        assert!(!dom.dominates(dead, block));
        if block != entry {
            assert!(!dom.dominates(block, entry));
            assert!(dom.strictly_dominates(entry, block));
        }
    }
    assert!(dom.strictly_dominates(entry, join));
    assert!(!dom.strictly_dominates(entry, entry));
    assert!(!dom.dominates(left, join));
    assert!(!dom.dominates(join, left));
    assert!(!dom.dominates(dead, dead));
    assert!(!dom.strictly_dominates(dead, dead));
}

#[test]
fn dominator_tree_loop_backedges() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let (f, [entry, header, body, exit]) = loop_cfg(&ctx);
    f.verify().unwrap();
    let cfg = ControlFlowGraph::new(&f);
    let dom = DominatorTree::new(&f, &cfg);

    assert_eq!(dom.reverse_post_order().len(), 4);
    assert_eq!(dom.immediate_dominator(header), Some(entry));
    assert_eq!(dom.immediate_dominator(body), Some(header));
    assert_eq!(dom.immediate_dominator(exit), Some(header));

    assert!(dom.dominates(header, body));
    assert!(dom.dominates(header, exit));
    assert!(dom.dominates(header, header));
    assert!(!dom.dominates(body, header));
    assert!(!dom.dominates(exit, header));
    assert!(!dom.dominates(body, exit));
    assert!(!dom.dominates(exit, body));
    assert!(dom.strictly_dominates(header, body));
    assert!(dom.strictly_dominates(header, exit));

    let mut children: Vec<_> = dom.children(header).collect();
    children.sort_by_key(|block| dom.reverse_post_order().iter().position(|b| b == block));
    assert_eq!(children.len(), 2);
    assert!(children.contains(&body));
    assert!(children.contains(&exit));
}

#[test]
fn dominance_frontier_for_diamond_and_loop() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let (f, [entry, left, right, join, dead]) = diamond(&ctx);
    f.verify().unwrap();
    let cfg = ControlFlowGraph::new(&f);
    let dom = DominatorTree::new(&f, &cfg);
    let frontier = DominanceFrontier::new(&f, &dom);

    assert_eq!(frontier.frontier(left), &[join]);
    assert_eq!(frontier.frontier(right), &[join]);
    assert!(frontier.frontier(join).is_empty());
    assert!(frontier.frontier(entry).is_empty());
    assert!(frontier.frontier(dead).is_empty());

    let (f, [entry, header, body, exit]) = loop_cfg(&ctx);
    f.verify().unwrap();
    let cfg = ControlFlowGraph::new(&f);
    let dom = DominatorTree::new(&f, &cfg);
    let frontier = DominanceFrontier::new(&f, &dom);

    assert_eq!(frontier.frontier(body), &[header]);
    assert_eq!(frontier.frontier(header), &[header]);
    assert!(frontier.frontier(exit).is_empty());
    assert!(frontier.frontier(entry).is_empty());
}

#[test]
fn manager_caches_topology_analyses_and_clears_on_none() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let (f, [entry, left, _right, join, dead]) = diamond(&ctx);
    f.verify().unwrap();
    let mut analyses = FunctionAnalysisManager::default();

    assert!(analyses.dominator_tree(&f).is_reachable(join));
    assert_eq!(analyses.dominance_frontier(&f).frontier(left), &[join]);
    assert!(analyses.dominance_frontier(&f).frontier(entry).is_empty());

    analyses.invalidate(PreservedAnalyses::Cfg);
    assert!(analyses.dominator_tree(&f).is_reachable(join));
    assert_eq!(analyses.dominance_frontier(&f).frontier(left), &[join]);

    analyses.invalidate(PreservedAnalyses::All);
    assert!(analyses.dominator_tree(&f).is_reachable(join));
    assert_eq!(analyses.dominance_frontier(&f).frontier(left), &[join]);

    // Changing the successor topology must be paired with stronger invalidation.
    join.set_terminator(Terminator::Branch(dead.edge(&[])));
    f.verify().unwrap();
    analyses.invalidate(PreservedAnalyses::None);
    assert!(analyses.dominator_tree(&f).is_reachable(dead));
    assert_eq!(
        analyses.dominator_tree(&f).immediate_dominator(dead),
        Some(join)
    );
    assert!(analyses.dominance_frontier(&f).frontier(join).is_empty());
}
