use super::{ControlFlowGraph, DominanceFrontier, DominatorTree};
use crate::Function;
use std::cell::OnceCell;

/// Which cached analyses remain valid after a function pass.
#[derive(Clone, Copy)]
pub enum PreservedAnalyses {
    /// Discard all cached analyses. Use this when unsure.
    None,
    /// Preserve the CFG and every analysis depending only on its topology, such
    /// as `ControlFlowGraph`, `DominatorTree`, and `DominanceFrontier`. Block
    /// identities, the entry block, and each block's ordered list of successor
    /// destinations must be unchanged. Edge arguments may change.
    Cfg,
    /// Preserve every cached analysis, for example after a read-only pass.
    All,
}

/// Scoped to one function pipeline. Invalidate after every pass.
#[derive(Default)]
pub struct FunctionAnalysisManager<'c> {
    cfg: OnceCell<ControlFlowGraph<'c>>,
    dom_tree: OnceCell<DominatorTree<'c>>,
    dom_frontier: OnceCell<DominanceFrontier<'c>>,
}
impl<'c> FunctionAnalysisManager<'c> {
    pub fn cfg(&self, f: &Function<'c>) -> &ControlFlowGraph<'c> {
        self.cfg.get_or_init(|| ControlFlowGraph::new(f))
    }
    pub fn dominator_tree(&self, f: &Function<'c>) -> &DominatorTree<'c> {
        self.dom_tree
            .get_or_init(|| DominatorTree::new(f, self.cfg(f)))
    }
    pub fn dominance_frontier(&self, f: &Function<'c>) -> &DominanceFrontier<'c> {
        self.dom_frontier
            .get_or_init(|| DominanceFrontier::new(f, self.dominator_tree(f)))
    }
    pub fn invalidate(&mut self, preserved: PreservedAnalyses) {
        match preserved {
            PreservedAnalyses::None => {
                self.cfg.take();
                self.dom_tree.take();
                self.dom_frontier.take();
            }
            PreservedAnalyses::Cfg | PreservedAnalyses::All => {}
        }
    }
}
pub trait FunctionPass {
    fn run(&mut self, function: &mut Function<'_>) {
        self.run_with_analyses(function, &mut FunctionAnalysisManager::default());
    }
    fn run_with_analyses<'c>(
        &mut self,
        f: &mut Function<'c>,
        _analyses: &mut FunctionAnalysisManager<'c>,
    ) -> PreservedAnalyses;
}

#[derive(Default)]
pub struct PassManager<'p> {
    passes: Vec<Box<dyn FunctionPass + 'p>>,
}
impl<'p> PassManager<'p> {
    pub fn add(&mut self, pass: impl FunctionPass + 'p) {
        self.passes.push(Box::new(pass));
    }
    pub fn run(&mut self, function: &mut Function<'_>) {
        let mut analyses = FunctionAnalysisManager::default();
        for pass in &mut self.passes {
            let preserved = pass.run_with_analyses(function, &mut analyses);
            analyses.invalidate(preserved);
        }
    }
}
