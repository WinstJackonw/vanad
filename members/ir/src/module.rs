use crate::Context;
use crate::{Function, Ty};
use intrusive_collections::{LinkedListLink, UnsafeRef, intrusive_adapter};
use vanad_support::ilist::SimpleIlist;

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

    pub(crate) functions: Vec<Function<'ctx>>,
    pub(crate) ctx: &'ctx Context,
}
impl<'ctx> Module<'ctx> {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn context(&self) -> &'ctx Context {
        self.ctx
    }
    pub fn append_function(&mut self, name: &str, ty: Ty<'ctx>) -> &mut Function<'ctx> {
        self.functions
            .push(Function::new(name.into(), ty, self.ctx.create_block()));
        self.functions.last_mut().unwrap()
    }
    pub fn functions(&self) -> impl Iterator<Item = &Function<'ctx>> {
        self.functions.iter()
    }
}
