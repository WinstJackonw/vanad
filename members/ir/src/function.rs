//! Function definitions and control flow.
use crate::{BlockArgument, BlockRef, Context, Operand, Symbol, Ty, Value};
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
pub struct Edge<'a, T = Value<'a>> {
    pub destination: BlockRef<'a>,
    pub arguments: &'a [T],
}

/// Uses `Value` when building a terminator and `Operand` once installed in a block.
#[derive(Clone, Copy, Debug)]
pub enum Terminator<'a, T = Value<'a>> {
    Unreachable,
    Return(Option<T>),
    Branch(Edge<'a, T>),
    Conditional {
        condition: T,
        yes: Edge<'a, T>,
        no: Edge<'a, T>,
    },
    Switch {
        value: T,
        default: Edge<'a, T>,
        cases: &'a [(T, Edge<'a, T>)],
    },
}

impl<'a, T> Terminator<'a, T> {
    pub fn successor(&self, i: usize) -> Option<&Edge<'a, T>> {
        match self {
            Self::Branch(e) if i == 0 => Some(e),
            Self::Conditional { yes, no, .. } => match i {
                0 => Some(yes),
                1 => Some(no),
                _ => None,
            },
            Self::Switch { default, cases, .. } => {
                if i == 0 {
                    Some(default)
                } else {
                    cases.get(i - 1).map(|(_, e)| e)
                }
            }
            _ => None,
        }
    }

    pub(crate) fn successor_edges(&self) -> impl Iterator<Item = &Edge<'a, T>> {
        (0..).map_while(|i| self.successor(i))
    }
}

impl<'a, T: Copy> Terminator<'a, T> {
    pub(crate) fn operands(&self) -> impl Iterator<Item = T> {
        let (direct, cases) = match *self {
            Self::Unreachable | Self::Branch(_) => (None, &[][..]),
            Self::Return(value) => (value, &[][..]),
            Self::Conditional { condition, .. } => (Some(condition), &[][..]),
            Self::Switch { value, cases, .. } => (Some(value), cases),
        };
        direct
            .into_iter()
            .chain(cases.iter().map(|&(value, _)| value))
            .chain(
                self.successor_edges()
                    .flat_map(|edge| edge.arguments)
                    .copied(),
            )
    }

    pub(crate) fn map_operands<U>(
        self,
        ctx: &'a Context,
        mut operand: impl FnMut(T) -> U,
        mut destination: impl FnMut(BlockRef<'a>) -> BlockRef<'a>,
    ) -> Terminator<'a, U> {
        let mut edge = |old: Edge<'a, T>, operand: &mut _| Edge {
            destination: destination(old.destination),
            arguments: ctx
                .arena
                .alloc_slice_fill_iter(old.arguments.iter().copied().map(operand)),
        };
        match self {
            Self::Unreachable => Terminator::Unreachable,
            Self::Return(value) => Terminator::Return(value.map(operand)),
            Self::Branch(branch) => Terminator::Branch(edge(branch, &mut operand)),
            Self::Conditional { condition, yes, no } => Terminator::Conditional {
                condition: operand(condition),
                yes: edge(yes, &mut operand),
                no: edge(no, &mut operand),
            },
            Self::Switch {
                value,
                default,
                cases,
            } => Terminator::Switch {
                value: operand(value),
                default: edge(default, &mut operand),
                cases: ctx.arena.alloc_slice_fill_iter(
                    cases
                        .iter()
                        .map(|&(key, branch)| (operand(key), edge(branch, &mut operand))),
                ),
            },
        }
    }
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
        for &old in self.blocks() {
            let new = blocks[&old];
            for operand in new.operations().flat_map(|op| op.operands()) {
                operand.set(values[&operand.value()]);
            }
            new.set_terminator(old.terminator().map_operands(
                ctx,
                |operand| values[&operand.value()],
                |block| blocks[&block],
            ));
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
            Terminator::Return(v) => v.map(Operand::value),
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
        let check = |e: &Edge<'a, Operand<'a>>| -> Result<(), String> {
            if !blocks.contains(&e.destination) || e.destination == self.entry() {
                return Err("invalid branch destination".into());
            }
            if !e
                .destination
                .arguments()
                .map(|a| a.ty())
                .eq(e.arguments.iter().map(|operand| operand.value().ty()))
            {
                return Err("branch argument mismatch".into());
            }
            Ok(())
        };
        for b in &self.blocks {
            let term = b.terminator();
            for edge in term.successor_edges() {
                check(edge)?;
            }
            if let Terminator::Return(value) = term
                && value.map_or_else(|| ctx.void_ty(), |operand| operand.value().ty())
                    != self.return_type
            {
                return Err("return type mismatch".into());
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
    assert_eq!(edge.arguments[0].value(), op.result().value());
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
    assert_eq!(key.uses().count(), 2);
    assert_eq!(zero.uses().count(), 2);
    assert_eq!(param.uses().count(), 1);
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
    assert_eq!(value.value(), copy.parameters().next().unwrap().value());
    assert_eq!(default.destination, dest);
    assert_eq!(default.arguments[0].value(), value.value());
    assert_eq!(cases[0].0.value().block(), copy.entry());
    assert_eq!(cases[0].1.destination, dest);
    assert_eq!(cases[0].1.arguments[0].value(), cases[0].0.value());
    assert!(matches!(dest.terminator(), Terminator::Return(Some(v)) if v.value().block() == dest));
    copy.entry().set_terminator(Terminator::Unreachable);
    assert!(value.value().use_empty());
    assert!(cases[0].0.value().use_empty());
    assert_eq!(key.uses().count(), 2);
    assert_eq!(zero.uses().count(), 2);
}

#[test]
fn replacing_terminator_updates_uses_and_cfg_values() {
    use crate::{User, analysis::ControlFlowGraph};
    use pin_init::PtrPinWith;

    let ctx = Box::pin_with(Context::new()).unwrap();
    let entry = ctx.create_block();
    let exit = ctx.create_block();
    let condition = entry.append_argument(ctx.i1_ty()).value();
    let value = entry.append_argument(ctx.i32_ty()).value();
    let replacement = entry.append_argument(ctx.i32_ty()).value();
    let param = exit.append_argument(ctx.i32_ty());
    exit.append_argument(ctx.i32_ty());
    let op_use = entry.append_freeze(value).operands().next().unwrap();
    let mut f = Function::new(ctx.symbol("choose"), ctx.i32_ty(), entry);
    f.append_block(exit);
    exit.set_terminator(Terminator::Return(Some(param.value())));
    entry.set_terminator(Terminator::Conditional {
        condition,
        yes: exit.edge(&[value, value]),
        no: exit.edge(&[value, replacement]),
    });
    let Terminator::Conditional { yes, .. } = entry.terminator() else {
        panic!("expected a conditional branch");
    };
    let first = yes.arguments[0];
    assert_ne!(first, yes.arguments[1]);
    assert_eq!(first.owner(), User::Terminator(entry));
    assert_eq!(value.uses().count(), 4);
    value
        .uses()
        .find(|&operand| operand == first)
        .unwrap()
        .set(replacement);
    assert_eq!(yes.arguments[0].value(), replacement);
    assert_eq!(yes.arguments[1].value(), value);
    let cfg = ControlFlowGraph::new(&f);
    let incoming = cfg
        .graph(&f)
        .incoming_values(param)
        .map(|(_, value)| value)
        .collect::<Vec<_>>();
    assert_eq!(incoming, [replacement, value]);

    entry.set_terminator(Terminator::Return(Some(value)));
    assert_eq!(value.uses().count(), 2);
    assert!(replacement.use_empty());
    assert!(condition.use_empty());
    entry.set_terminator(Terminator::Unreachable);
    assert_eq!(value.uses().collect::<Vec<_>>(), [op_use]);
    assert_eq!(param.value().uses().count(), 1);

    let stale_update = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| first.set(value)));
    assert!(stale_update.is_err());
    assert_eq!(value.uses().collect::<Vec<_>>(), [op_use]);
    assert!(replacement.use_empty());
}
