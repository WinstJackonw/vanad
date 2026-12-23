mod context;
mod ir;

pub use context::Context;
pub mod module;
pub use ir::{Ty, Type, globals::*, ops::*};
pub use module::{FunctionMut, GlobalAttributes, GlobalVariable, Module, ModuleSymbol};
pub mod aarch64;
pub mod bitcode;
pub mod codegen;
mod function;
pub mod pass;
pub use function::*;
mod symbol;
pub use symbol::Symbol;
pub mod analysis;
