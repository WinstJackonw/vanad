use crate::Context;
use intrusive_collections::{LinkedListLink, UnsafeRef, intrusive_adapter};
use std::ptr::NonNull;
use vanad_support::ilist::{IntrusiveList, SimpleIlist};

pub(crate) struct Operation<T> {
    link: LinkedListLink,
    pub(crate) data: T,
}

impl<T> Operation<T> {
    pub(crate) fn new(data: T) -> Self {
        Self {
            link: LinkedListLink::new(),
            data,
        }
    }
}

intrusive_adapter!(
    pub(crate) OperationAdapter<T> = UnsafeRef<Operation<T>>: Operation<T> { link => LinkedListLink }
);
pub(crate) type OperationList<T> = SimpleIlist<OperationAdapter<T>>;

pub struct Module<'ctx> {
    pub(crate) name: Box<str>,
    pub(crate) operations: OperationList<FunctionOperation<'ctx>>,
    pub(crate) ctx: &'ctx Context,
}

/// A module-level operation with a single entry block.
#[derive(Clone, Copy, Debug)]
pub struct FunctionOperation<'ctx> {
    pub name: &'ctx str,
    //    pub block: Block<'ctx>,
}

impl<'ctx> Module<'ctx> {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn context(&self) -> &'ctx Context {
        self.ctx
    }

    pub fn append_function(&mut self, name: &str) -> FunctionOperation<'ctx> {
        let function = FunctionOperation {
            name: self.ctx.arena.alloc_str(name),
            //           block: self.ctx.create_block(),
        };
        let node = self.ctx.arena.alloc(Operation::new(function));
        // Fresh, unlinked arena storage outlives the module.
        unsafe { self.operations.push_back_raw(NonNull::from(node)) };
        function
    }

    pub fn functions(&self) -> impl Iterator<Item = FunctionOperation<'ctx>> + '_ {
        self.operations.iter().map(|op| op.data)
    }
}
