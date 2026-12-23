use super::ControlFlowGraph;
use crate::Function;
use std::cell::OnceCell;

/// Which cached analyses remain valid after a function pass.
#[derive(Clone, Copy)]
pub enum PreservedAnalyses {
    /// Discard all cached analyses. Use this when unsure.
    None,
    /// Preserve the CFG only. Block identities and each block's ordered list
    /// of successor destinations must be unchanged. Edge arguments may change.
    Cfg,
    /// Preserve every cached analysis, for example after a read-only pass.
    All,
}

/// Scoped to one function pipeline. Invalidate after every pass.
#[derive(Default)]
pub struct FunctionAnalysisManager<'c> {
    cfg: OnceCell<ControlFlowGraph<'c>>,
}
impl<'c> FunctionAnalysisManager<'c> {
    pub fn cfg(&self, f: &Function<'c>) -> &ControlFlowGraph<'c> {
        self.cfg.get_or_init(|| ControlFlowGraph::new(f))
    }
    pub fn invalidate(&mut self, preserved: PreservedAnalyses) {
        if matches!(preserved, PreservedAnalyses::None) {
            self.cfg.take();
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
