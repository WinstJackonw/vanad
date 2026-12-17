// TODO: Block(Ref?) Value
use crate::{BlockArgument, BlockRef, Ty, Value};
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum GlobalLinkage {
    #[default]
    External = 0,
    Appending = 2,
    Internal = 3,
    Private = 9,
    ExternalWeak = 7,
    Common = 8,
    AvailableExternally = 12,
    Weak = 16,
    WeakOdr = 17,
    LinkOnce = 18,
    LinkOnceOdr = 19,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum UnnamedAddress {
    #[default]
    None = 0,
    Global = 1,
    Local = 2,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Visibility {
    #[default]
    Default = 0,
    Hidden = 1,
    Protected = 2,
}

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
    // In FUNC_CODE_INST_CALL the convention begins at bit one. Bit zero
    // and the high marker bits are independent tail and fast-math flags.
    pub(crate) const CALL_MASK: u64 = (Self::MAX_ID as u64) << 1;
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FunctionSymbol {
    pub calling_convention: CallingConvention,
    pub no_inline: bool,
    pub visibility: Visibility,
    pub unnamed_address: UnnamedAddress,
    pub dso_local: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ThreadLocalMode {
    #[default]
    None = 0,
    GeneralDynamic = 1,
    LocalDynamic = 2,
    InitialExec = 3,
    LocalExec = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComdatSelection {
    Any = 1,
    ExactMatch = 2,
    Largest = 3,
    NoDuplicates = 4,
    SameSize = 5,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Comdat<'a> {
    pub name: &'a [u8],
    pub selection: ComdatSelection,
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
    pub symbol: FunctionSymbol,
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

#[derive(Clone)]
pub struct Function<'a> {
    pub attributes: FunctionAttributes<'a>,
    pub return_type: Ty<'a>,
    pub name: String,
    pub blocks: Vec<Block<'a>>,
}

impl<'a> Function<'a> {
    pub fn new(name: String, return_type: Ty<'a>, entry: BlockRef<'a>) -> Self {
        Self {
            name,
            return_type,
            blocks: vec![Block {
                body: entry,
                terminator: Terminator::Unreachable,
            }],
            attributes: Default::default(),
        }
    }
    pub fn single(name: String, block: BlockRef<'a>, returned: Option<Value<'a>>) -> Self {
        Self {
            name,
            return_type: returned.map_or_else(|| block.context().void_ty(), Value::ty),
            blocks: vec![Block {
                body: block,
                terminator: Terminator::Return(returned),
            }],
            attributes: Default::default(),
        }
    }
    pub(crate) fn rebuild_single<'b>(
        &self,
        block: BlockRef<'b>,
        returned: Option<Value<'b>>,
    ) -> Function<'b>
    where
        'a: 'b,
    {
        Function {
            attributes: self.attributes.clone(),
            ..Function::single(self.name.clone(), block, returned)
        }
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn return_type(&self) -> Ty<'a> {
        self.return_type
    }
    pub fn entry_block(&self) -> BlockRef<'a> {
        self.blocks[0].body
    }
    pub fn blocks(&self) -> &[Block<'a>] {
        &self.blocks
    }
    pub fn append_block(&mut self, block: BlockRef<'a>, term: Terminator<'a>) {
        self.blocks.push(Block::new(block, term))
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
        match self.blocks.as_slice() {
            [
                Block {
                    terminator: Terminator::Return(v),
                    ..
                },
            ] => *v,
            _ => None,
        }
    }
    pub fn is_single_return(&self) -> bool {
        matches!(
            self.blocks.as_slice(),
            [Block {
                terminator: Terminator::Return(_),
                ..
            }]
        )
    }
    pub fn verify(&self) -> Result<(), String> {
        let mut blocks = std::collections::HashSet::new();
        if self.blocks.is_empty() {
            return Err("missing entry".into());
        }
        for Block { body: b, .. } in &self.blocks {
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
