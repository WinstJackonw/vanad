//! Function definitions and control flow.
use crate::{BlockArgument, BlockRef, Context, Symbol, Ty, Value};
use crate::{Comdat, GlobalLinkage, UnnamedAddress, Visibility};
use hashbrown::HashMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CallingConvention(u16);

impl CallingConvention {
    pub const C: Self = Self(0);
    pub const FAST: Self = Self(8);
    pub const COLD: Self = Self(9);
    pub const MAX_ID: u16 = 1023;

    pub fn new(id: u16) -> Option<Self> {
        (id <= Self::MAX_ID).then_some(Self(id))
    }
    pub fn id(self) -> u16 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FunctionProperties {
    pub calling_convention: CallingConvention,
    pub no_inline: bool,
    pub visibility: Visibility,
    pub unnamed_address: UnnamedAddress,
    pub dso_local: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterExtension {
    Sign = 24,
    Zero = 34,
}

/// A successor carries one SSA value for each argument of its destination.
#[derive(Clone, Copy, Debug)]
pub struct Edge<'a> {
    pub destination: BlockRef<'a>,
    pub arguments: &'a [Value<'a>],
}
#[derive(Clone, Copy, Debug)]
pub enum Terminator<'a> {
    Unreachable,
    Return(Option<Value<'a>>),
    Branch(Edge<'a>),
    Conditional {
        condition: Value<'a>,
        yes: Edge<'a>,
        no: Edge<'a>,
    },
    Switch {
        value: Value<'a>,
        default: Edge<'a>,
        cases: &'a [(Value<'a>, Edge<'a>)],
    },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FunctionAttributes<'a> {
    pub comdat: Option<Comdat<'a>>,
    pub properties: FunctionProperties,
    pub section: Option<&'a [u8]>,
    pub alignment: u32,
    pub linkage: GlobalLinkage,
    pub return_extension: Option<ParameterExtension>,
    pub parameter_attributes: Vec<Vec<u64>>,
}
/// Blocks are in layout order, with the entry first.
pub struct Function<'ctx> {
    symbol: Symbol<'ctx>,
    variadic: bool,
    pub(crate) return_type: Ty<'ctx>,
    pub(crate) attributes: FunctionAttributes<'ctx>,
    blocks: Vec<BlockRef<'ctx>>,
}

impl<'a> Function<'a> {
    pub fn new(symbol: Symbol<'a>, return_type: Ty<'a>, entry: BlockRef<'a>) -> Self {
        Self {
            symbol,
            return_type,
            variadic: false,
            attributes: Default::default(),
            blocks: vec![entry],
        }
    }

    pub fn single(name: &str, block: BlockRef<'a>, returned: Option<Value<'a>>) -> Self {
        let ctx = block.context();
        block.set_terminator(Terminator::Return(returned));
        Self::new(
            ctx.symbol(name),
            returned.map_or_else(|| ctx.void_ty(), Value::ty),
            block,
        )
    }

    /// Copy a well-formed definition into fresh blocks in the same context.
    pub fn deep_clone(&self) -> Self {
        let ctx = self.context();
        let mut blocks = HashMap::new();
        let mut values = HashMap::new();
        for &old in self.blocks() {
            let new = ctx.create_block();
            blocks.insert(old, new);
            for arg in old.arguments() {
                values.insert(arg.value(), new.append_argument(arg.ty()).value());
            }
            for op in old.operations() {
                let inputs = op.operands().map(|o| o.value()).collect::<Vec<_>>();
                let copy = new.append(op.kind(), op.result().value().ty(), &inputs);
                copy.copy_attributes_from(op);
                values.insert(op.result().value(), copy.result().value());
            }
        }
        // Layout order need not be dominance order. Resolve uses only once
        // every definition has a new identity.
        let edge = |e: Edge<'a>| Edge {
            destination: blocks[&e.destination],
            arguments: ctx
                .arena
                .alloc_slice_fill_iter(e.arguments.iter().map(|v| values[v])),
        };
        for &old in self.blocks() {
            let new = blocks[&old];
            for operand in new.operations().flat_map(|op| op.operands()) {
                operand.set(values[&operand.value()]);
            }
            use Terminator::*;
            new.set_terminator(match old.terminator() {
                Unreachable => Unreachable,
                Return(v) => Return(v.map(|v| values[&v])),
                Branch(e) => Branch(edge(e)),
                Conditional { condition, yes, no } => Conditional {
                    condition: values[&condition],
                    yes: edge(yes),
                    no: edge(no),
                },
                Switch {
                    value,
                    default,
                    cases,
                } => Switch {
                    value: values[&value],
                    default: edge(default),
                    cases: ctx
                        .arena
                        .alloc_slice_fill_iter(cases.iter().map(|(v, e)| (values[v], edge(*e)))),
                },
            });
        }
        Self {
            symbol: self.symbol,
            variadic: self.variadic,
            return_type: self.return_type,
            attributes: self.attributes.clone(),
            blocks: self.blocks.iter().map(|b| blocks[b]).collect(),
        }
    }

    pub fn context(&self) -> &'a Context {
        self.entry().context()
    }
    pub fn symbol(&self) -> Symbol<'a> {
        self.symbol
    }
    pub fn name(&self) -> &'a str {
        self.symbol.as_str()
    }

    /// Derive the signature from the current entry arguments.
    pub fn signature(&self) -> Ty<'a> {
        let params: Vec<_> = self.parameters().map(|arg| arg.ty()).collect();
        self.context()
            .function_ty(self.return_type, &params, self.variadic)
    }

    pub fn is_variadic(&self) -> bool {
        self.variadic
    }

    pub fn set_variadic(&mut self, variadic: bool) {
        self.variadic = variadic;
    }

    pub fn entry(&self) -> BlockRef<'a> {
        self.blocks[0]
    }
    pub fn return_type(&self) -> Ty<'a> {
        self.return_type
    }
    pub fn blocks(&self) -> &[BlockRef<'a>] {
        &self.blocks
    }
    pub fn append_block(&mut self, block: BlockRef<'a>) {
        assert!(std::ptr::eq(self.context(), block.context()));
        self.blocks.push(block);
    }
    pub fn retain_blocks(&mut self, mut keep: impl FnMut(BlockRef<'a>) -> bool) {
        let entry = self.entry();
        self.blocks.retain(|&b| b == entry || keep(b));
    }
    pub fn parameters(&self) -> impl Iterator<Item = BlockArgument<'a>> + use<'a> {
        self.entry().arguments()
    }
    pub fn attributes(&self) -> &FunctionAttributes<'a> {
        &self.attributes
    }
    pub fn attributes_mut(&mut self) -> &mut FunctionAttributes<'a> {
        &mut self.attributes
    }
    pub fn parameter_attributes(&self, index: usize) -> &[u64] {
        self.attributes
            .parameter_attributes
            .get(index)
            .map_or(&[], Vec::as_slice)
    }
    pub fn returned(&self) -> Option<Value<'a>> {
        if self.blocks.len() != 1 {
            return None;
        }
        match self.entry().terminator() {
            Terminator::Return(v) => v,
            _ => None,
        }
    }
    pub fn is_single_return(&self) -> bool {
        self.blocks.len() == 1 && matches!(self.entry().terminator(), Terminator::Return(_))
    }
    pub fn verify(&self) -> Result<(), String> {
        let mut blocks = std::collections::HashSet::new();
        if self.blocks.is_empty() {
            return Err("missing entry".into());
        }
        let ctx = self.context();
        if ctx.symbol(self.name()) != self.symbol() {
            return Err("function symbol belongs to another context".into());
        }
        let mut names = std::collections::HashSet::new();
        for b in &self.blocks {
            if !std::ptr::eq(b.context(), ctx) {
                return Err("block belongs to another context".into());
            }
            for name in b.operations().filter_map(|op| op.symbol()) {
                if !names.insert(name.as_str()) {
                    return Err(format!("duplicate value name {name}"));
                }
            }
            if !blocks.insert(*b) {
                return Err("duplicate block".into());
            }
        }
        let check = |e: &Edge<'a>| -> Result<(), String> {
            if !blocks.contains(&e.destination) || e.destination == self.entry() {
                return Err("invalid branch destination".into());
            }
            if !e
                .destination
                .arguments()
                .map(|a| a.ty())
                .eq(e.arguments.iter().map(|v| v.ty()))
            {
                return Err("branch argument mismatch".into());
            }
            Ok(())
        };
        for b in &self.blocks {
            match &b.terminator() {
                Terminator::Branch(e) => check(e)?,
                Terminator::Conditional { yes, no, .. } => {
                    check(yes)?;
                    check(no)?
                }
                Terminator::Switch { default, cases, .. } => {
                    check(default)?;
                    for (_, e) in *cases {
                        check(e)?
                    }
                }
                Terminator::Return(v)
                    if v.map_or_else(|| self.entry().context().void_ty(), Value::ty)
                        != self.return_type =>
                {
                    return Err("return type mismatch".into());
                }
                _ => {}
            }
        }
        Ok(())
    }
}

#[test]
fn clone_remaps_loop_and_ssa_values() {
    use pin_init::PtrPinWith;
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let arg = entry.append_argument(ctx.i32_ty()).value();
    let body = ctx.create_block();
    let phi = body.append_argument(ctx.i32_ty()).value();
    let result = body.append_freeze(phi).result().value();
    let mut f = Function::new(ctx.symbol("loop"), ctx.void_ty(), entry);
    f.append_block(body);
    for (block, value) in [(entry, arg), (body, result)] {
        block.set_terminator(Terminator::Branch(body.edge(&[value])));
    }
    let mut copy = f.deep_clone();
    copy.verify().unwrap();
    let cloned = copy.blocks()[1];
    assert_ne!(cloned, body);
    let op = cloned.operations().next().unwrap();
    assert_eq!(op.operands().next().unwrap().value().block(), cloned);
    let Terminator::Branch(edge) = cloned.terminator() else {
        panic!()
    };
    assert_eq!(edge.destination, cloned);
    assert_eq!(edge.arguments, &[op.result().value()]);
    copy.entry().set_terminator(Terminator::Return(None));
    copy.retain_blocks(|_| false);
    assert!(copy.is_single_return());
    assert!(matches!(entry.terminator(), Terminator::Branch(_)));
    f.verify().unwrap();
}

#[test]
fn clone_remaps_switch_and_return() {
    use pin_init::PtrPinWith;
    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let key = entry.append_argument(ctx.i32_ty()).value();
    let zero = entry
        .append_constant(ctx.i32_ty(), crate::Constant::Integer(&[0; 4]))
        .result()
        .value();
    let exit = ctx.create_block();
    let param = exit.append_argument(ctx.i32_ty()).value();
    exit.set_terminator(Terminator::Return(Some(param)));
    entry.set_switch(key, exit.edge(&[key]), &[(zero, exit.edge(&[zero]))]);
    let mut f = Function::new(ctx.symbol("choose"), ctx.i32_ty(), entry);
    f.append_block(exit);
    let copy = f.deep_clone();
    copy.verify().unwrap();
    let Terminator::Switch {
        value,
        default,
        cases,
    } = copy.entry().terminator()
    else {
        panic!()
    };
    let dest = copy.blocks()[1];
    assert_eq!(value, copy.parameters().next().unwrap().value());
    assert_eq!(default.destination, dest);
    assert_eq!(default.arguments, &[value]);
    assert_eq!(cases[0].0.block(), copy.entry());
    assert_eq!(cases[0].1.destination, dest);
    assert_eq!(cases[0].1.arguments, &[cases[0].0]);
    assert!(matches!(dest.terminator(),Terminator::Return(Some(v)) if v.block()==dest));
}
