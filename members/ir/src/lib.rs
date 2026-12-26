mod context;
mod ir;

pub use context::Context;
pub mod ll;
pub mod module;
pub use ir::{Ty, Type, equivalence::OperationEquivalence, globals::*, ops::*};
pub use module::{FunctionMut, GlobalAttributes, GlobalVariable, Module, ModuleSymbol};
// pub mod aarch64;
// pub mod bitcode;
// pub mod codegen;
mod function;
pub mod pass {
    pub mod cleanup;
    pub mod cse;
    pub mod gvn;
    // pub mod inline;
    pub mod mem2reg;
    pub mod remove_dead_block;
    pub mod sccp;
    pub mod ssapre;
    pub mod tre;
    pub use crate::analysis::{FunctionPass, PassManager};
    pub use cse::Cse;
    pub use gvn::GVN;
    // pub use inline::{InlineConfig, Inliner};
    pub use mem2reg::Mem2Reg;
    pub use remove_dead_block::RemoveDeadBlock;
    pub use sccp::Sccp;
    pub use ssapre::SSAPRE;
    pub use tre::Tre;

    fn rewrite_successors<'c>(
        block: crate::BlockRef<'c>,
        mut rewrite: impl FnMut(crate::Edge<'c, crate::Operand<'c>>) -> crate::Edge<'c>,
    ) {
        use crate::Terminator;
        let term = block.terminator();
        match term {
            Terminator::Branch(edge) => block.set_terminator(Terminator::Branch(rewrite(edge))),
            Terminator::Conditional { condition, yes, no } => {
                block.set_terminator(Terminator::Conditional {
                    condition: condition.value(),
                    yes: rewrite(yes),
                    no: rewrite(no),
                })
            }
            Terminator::Switch {
                value,
                default,
                cases,
            } => {
                let default = rewrite(default);
                let cases: Vec<_> = cases
                    .iter()
                    .map(|&(key, edge)| (key, rewrite(edge)))
                    .collect();
                block.set_switch(value.value(), default, &cases);
            }
            Terminator::Return(_) | Terminator::Unreachable => unreachable!(),
        }
    }
}
pub use function::*;
mod symbol;
pub use symbol::Symbol;
pub mod analysis;
