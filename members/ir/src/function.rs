//! Function definitions and control flow.
use crate::{BlockArgument, BlockRef, Context, Symbol, Ty, Value};
use crate::{Comdat, GlobalLinkage, UnnamedAddress, Visibility};
use vanad_support::ilist::OwnedIlist;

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
#[derive(Clone, Debug)]
pub struct Edge<'a> {
    pub destination: BlockRef<'a>,
    pub arguments: Vec<Value<'a>>,
}
#[derive(Clone, Debug)]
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
        cases: Vec<(Value<'a>, Edge<'a>)>,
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
/// A basic block and its outgoing control flow. Edges identify the body by reference.
#[derive(Clone, Debug)]
pub struct Block<'a> {
    pub body: BlockRef<'a>,
    pub terminator: Terminator<'a>,
}

impl<'a> Block<'a> {
    pub fn new(body: BlockRef<'a>, terminator: Terminator<'a>) -> Self {
        Self { body, terminator }
    }
}

/// A definition always has an entry block. Its arguments are the parameters.
/// Cloning copies the CFG and attributes, sharing context-owned block bodies.
#[derive(Clone)]
pub struct Function<'ctx> {
    symbol: Symbol<'ctx>,
    variadic: bool,
    pub(crate) return_type: Ty<'ctx>,
    pub(crate) attributes: FunctionAttributes<'ctx>,
    pub(crate) blocks: OwnedIlist<Block<'ctx>>,
}

impl<'a> Function<'a> {
    pub fn new(symbol: Symbol<'a>, return_type: Ty<'a>, entry: BlockRef<'a>) -> Self {
        Self::from_blocks(
            symbol,
            return_type,
            [Block::new(entry, Terminator::Unreachable)],
        )
    }

    pub fn from_blocks(
        symbol: Symbol<'a>,
        return_type: Ty<'a>,
        blocks: impl IntoIterator<Item = Block<'a>>,
    ) -> Self {
        let blocks: OwnedIlist<_> = blocks.into_iter().collect();
        Self::from_parts(symbol, return_type, blocks, FunctionAttributes::default())
    }

    pub(crate) fn from_parts(
        symbol: Symbol<'a>,
        return_type: Ty<'a>,
        blocks: OwnedIlist<Block<'a>>,
        attributes: FunctionAttributes<'a>,
    ) -> Self {
        assert!(!blocks.is_empty(), "function requires an entry block");
        Self {
            symbol,
            variadic: false,
            return_type,
            blocks,
            attributes,
        }
    }

    pub fn single(name: &str, block: BlockRef<'a>, returned: Option<Value<'a>>) -> Self {
        let ctx = block.context();
        Self::from_blocks(
            ctx.symbol(name),
            returned.map_or_else(|| ctx.void_ty(), Value::ty),
            [Block::new(block, Terminator::Return(returned))],
        )
    }

    pub(crate) fn rebuild<'b>(&self, blocks: OwnedIlist<Block<'b>>) -> Function<'b>
    where
        'a: 'b,
    {
        let mut function = Function::from_parts(
            self.symbol,
            self.return_type,
            blocks,
            self.attributes.clone(),
        );
        function.variadic = self.variadic;
        function
    }

    pub(crate) fn rebuild_single<'b>(
        &self,
        block: BlockRef<'b>,
        returned: Option<Value<'b>>,
    ) -> Function<'b>
    where
        'a: 'b,
    {
        self.rebuild(
            [Block::new(block, Terminator::Return(returned))]
                .into_iter()
                .collect(),
        )
    }

    pub fn context(&self) -> &'a Context {
        self.entry_block().context()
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

    pub fn entry(&self) -> &Block<'a> {
        self.blocks.front().unwrap()
    }
    pub fn entry_mut(&mut self) -> &mut Block<'a> {
        self.blocks.front_mut().unwrap()
    }
    pub fn return_type(&self) -> Ty<'a> {
        self.return_type
    }
    pub fn entry_block(&self) -> BlockRef<'a> {
        self.entry().body
    }
    pub fn blocks(&self) -> impl DoubleEndedIterator<Item = &Block<'a>> + ExactSizeIterator {
        self.blocks.iter()
    }
    pub fn blocks_mut(&mut self) -> impl Iterator<Item = &mut Block<'a>> {
        self.blocks.iter_mut()
    }
    pub fn append_block(&mut self, block: BlockRef<'a>, term: Terminator<'a>) {
        self.blocks.push_back(Block::new(block, term))
    }
    pub fn parameters(&self) -> impl Iterator<Item = BlockArgument<'a>> + use<'a> {
        self.entry_block().arguments()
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
        match self.blocks.front()?.terminator {
            Terminator::Return(v) => v,
            _ => None,
        }
    }
    pub fn is_single_return(&self) -> bool {
        self.blocks.len() == 1
            && matches!(
                self.blocks.front().unwrap().terminator,
                Terminator::Return(_)
            )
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
        for Block { body: b, .. } in &self.blocks {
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
            if !blocks.contains(&e.destination) || e.destination == self.entry_block() {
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
        for Block { terminator: t, .. } in &self.blocks {
            match t {
                Terminator::Branch(e) => check(e)?,
                Terminator::Conditional { yes, no, .. } => {
                    check(yes)?;
                    check(no)?
                }
                Terminator::Switch { default, cases, .. } => {
                    check(default)?;
                    for (_, e) in cases {
                        check(e)?
                    }
                }
                Terminator::Return(v)
                    if v.map_or_else(|| self.entry_block().context().void_ty(), Value::ty)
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
fn cloned_blocks_share_bodies_and_have_independent_terminators() {
    use pin_init::PtrPinWith;
    let ctx = Box::pin_with(crate::Context::new()).unwrap();
    let entry = ctx.create_block();
    let exit = ctx.create_block();
    let mut f = Function::single("f", entry, None);
    assert!(f.is_single_return());
    f.append_block(exit, Terminator::Return(None));
    assert!(!f.is_single_return());
    let mut copy = f.clone();
    copy.blocks_mut().next().unwrap().terminator = Terminator::Branch(Edge {
        destination: exit,
        arguments: vec![],
    });
    assert_eq!(copy.entry_block(), entry);
    assert_eq!(
        copy.blocks().map(|b| b.body).collect::<Vec<_>>(),
        [entry, exit]
    );
    assert!(matches!(
        f.blocks().next().unwrap().terminator,
        Terminator::Return(None)
    ));
    copy.verify().unwrap();
}
