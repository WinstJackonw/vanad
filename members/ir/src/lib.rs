mod context;
mod ir;

pub use context::Context;
pub mod module;
pub use ir::{Ty, Type, equivalence::OperationEquivalence, globals::*, ops::*};
pub use module::{FunctionMut, GlobalAttributes, GlobalVariable, Module, ModuleSymbol};
// pub mod aarch64;
// pub mod bitcode;
// pub mod codegen;
mod function;
pub mod pass {
    pub mod cse;
    pub mod inline;
    pub mod mem2reg;
    pub mod remove_dead_block;
    pub mod sccp;
    pub mod tre;
    pub use crate::analysis::{FunctionPass, PassManager};
    pub use cse::Cse;
    pub use inline::{InlineConfig, Inliner};
    pub use mem2reg::Mem2Reg;
    pub use remove_dead_block::RemoveDeadBlock;
    pub use sccp::Sccp;
    pub use tre::Tre;
}
pub use function::*;
mod symbol;
pub use symbol::Symbol;
pub mod analysis;
