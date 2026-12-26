use super::{Ty, Type};
use crate::Context;
use std::{
    alloc::Layout,
    cell::{Cell, RefCell},
    marker::PhantomData,
    num::NonZeroUsize,
    ptr::NonNull,
};
use vanad_support::ilist::{IntrusiveList, Node, NodeAdapter, SimpleIlist};

/// Instruction kinds modeled after LLVM IR.
///
/// This is a reference inventory rather than a list of
/// supported instructions. Only a subset will be implemented.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OpKind<'a> {
    Call(Callee<'a>),
    /// unsupported.
    AtomicLoad(AtomicAccess),
    /// unsupported.
    AtomicRmw(AtomicRmwOp, AtomicAccess),
    /// unsupported.
    CmpXchg(CompareExchange),
    /// unsupported
    ExtractValue(&'a [u32]),
    /// unsupported for now
    ExtractElement,
    /// as above
    InsertElement,
    /// as above
    ShuffleVector,
    InsertValue(&'a [u32]),
    /// unsupported.
    AtomicStore(AtomicAccess),
    /// unsupported.
    Fence(FenceOrdering, SyncScope),
    Binary(BinOp),
    Cast(CastOp),
    // byte type/op are unsupported
    BitExtract,
    BitInsert,
    Freeze,
    FNeg,
    GetElementPtr(Ty<'a>),
    Select,
    Alloca {
        element: Ty<'a>,
        align: u32,
    },
    Store {
        align: u32,
        volatile: bool,
    },
    Load {
        align: u32,
        volatile: bool,
    },
    ICmp(IntPredicate),
    FCmp(FloatPredicate),
    Constant(&'a Constant<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Callee<'a> {
    Direct(crate::Symbol<'a>),
    /// Function pointer is stored in operand.
    /// unsupported
    Indirect,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum TailCallKind {
    None = 0,
    Tail = 1,
    MustTail = 16385,
    NoTail = 65536,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    UDiv,
    SDiv,
    URem,
    SRem,
    Shl,
    LShr,
    AShr,
    And,
    Or,
    Xor,
    FAdd,
    FSub,
    FMul,
    FDiv,
    FRem,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CastOp {
    Trunc,
    ZExt,
    SExt,
    FPToUI,
    FPToSI,
    UIToFP,
    SIToFP,
    // unsupported
    FPTrunc,
    /// as above
    FPExt,
    /// No Pointer Casts
    PtrToInt,
    IntToPtr,
    Bitcast,
    AddrSpaceCast,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntPredicate {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum FloatPredicate {
    False,
    Oeq,
    Ogt,
    Oge,
    Olt,
    Ole,
    One,
    Ord,
    Uno,
    Ueq,
    Ugt,
    Uge,
    Ult,
    Ule,
    Une,
    True,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Constant<'ctx> {
    Undef,
    Poison,
    NullPointer,
    /// Zero-filled array or record, independent of the target layout.
    AggregateZero,
    Aggregate(&'ctx [Constant<'ctx>]),
    /// Contiguous little-endian data for arrays of 8/16/32/64-bit numeric elements.
    ByteArray(&'ctx [u8]),
    GlobalAddress(crate::Symbol<'ctx>),
    AddressCast {
        source: Ty<'ctx>,
        value: &'ctx Constant<'ctx>,
    },
    /// Module initializer with a symbolic base and constant indices.
    GlobalGep {
        name: crate::Symbol<'ctx>,
        element: Ty<'ctx>,
        flags: u64,
        indices: &'ctx [(Ty<'ctx>, &'ctx [u8])],
    },
    /// Unsigned bit pattern, least significant byte first.
    Integer(&'ctx [u8]),
    Float(u32),
    Double(u64),
    /// Lanes in index order, each padded to a whole number of little-endian bytes.
    Vector(&'ctx [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum FenceOrdering {
    Acquire = 3,
    Release = 4,
    AcqRel = 5,
    SeqCst = 6,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SyncScope {
    SingleThread = 0,
    System = 1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum AtomicOrdering {
    Unordered = 1,
    Monotonic = 2,
    Acquire = 3,
    Release = 4,
    AcqRel = 5,
    SeqCst = 6,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AtomicAccess {
    pub ordering: AtomicOrdering,
    pub scope: SyncScope,
    pub align: u32,
    pub volatile: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum AtomicRmwOp {
    Exchange,
    Add,
    Sub,
    And,
    Nand,
    Or,
    Xor,
    Max,
    Min,
    UMax,
    UMin,
    FAdd = 11,
    FSub,
    FMax,
    FMin,
    UIncWrap = 15,
    UDecWrap,
    USubCond,
    USubSat,
    FMaximum,
    FMinimum,
    FMaximumNum,
    FMinimumNum,
}

impl AtomicRmwOp {
    pub(crate) fn accepts_type(self, ty: Ty) -> bool {
        use AtomicRmwOp::*;
        let floating = matches!(
            self,
            FAdd | FSub | FMin | FMax | FMinimum | FMaximum | FMinimumNum | FMaximumNum
        );
        match ty.as_type() {
            Type::Float | Type::Double => floating || self == Exchange,
            Type::Integer(_) => !floating,
            Type::Pointer(_) => self == Exchange,
            _ => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CompareExchange {
    pub success: AtomicAccess,
    pub failure: AtomicOrdering,
    pub weak: bool,
}
impl CompareExchange {
    pub(crate) fn valid(self) -> bool {
        self.success.align.is_power_of_two()
            && self.success.ordering != AtomicOrdering::Unordered
            && matches!(
                self.failure,
                AtomicOrdering::Monotonic | AtomicOrdering::Acquire | AtomicOrdering::SeqCst
            )
    }
}

macro_rules! handle {
    ($name:ident, $node:ident) => {
        #[repr(transparent)]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub struct $name<'a>(NonNull<$node<'a>>);
        impl<'a> $name<'a> {
            fn node(self) -> &'a $node<'a> {
                // Handles are created only from initialized, context-owned stable storage.
                unsafe { self.0.as_ref() }
            }
        }
    };
}

handle!(Value, ValueData);
handle!(Op, OpNode);
handle!(BlockRef, BlockData);
handle!(BlockArgument, ArgumentStorage);
handle!(Operand, UseData);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct OpResult<'a>(Value<'a>);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueDef<'a> {
    Argument(BlockArgument<'a>),
    Result(OpResult<'a>),
}

type Link<'a> = Cell<Option<Operand<'a>>>;

struct ValueData<'a> {
    tagged_ty: NonNull<Type<'a>>,
    first_use: Link<'a>,
}

#[repr(C)]
struct ValueStorage<'a, D> {
    data: ValueData<'a>,
    def: D,
}

type ArgumentStorage<'a> = ValueStorage<'a, ArgumentData<'a>>;
type OperationStorage<'a> = ValueStorage<'a, OpNode<'a>>;

struct ArgumentData<'a> {
    block: BlockRef<'a>,
    index: usize,
    next: Cell<Option<BlockArgument<'a>>>,
}

struct BlockData<'a> {
    terminator: Cell<crate::Terminator<'a, Operand<'a>>>,
    ctx: &'a Context,
    operations: RefCell<SimpleIlist<NodeAdapter<OpData<'a>>>>,
    first_arg: Cell<Option<BlockArgument<'a>>>,
    last_arg: Cell<Option<BlockArgument<'a>>>,
}

type OpNode<'a> = Node<OpData<'a>>;

/// Per-call state is independent of the hashable operation kind.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub(crate) struct CallData<'a> {
    extensions: &'a [(usize, crate::ParameterExtension)],
    variadic_fixed_count: Option<usize>,
    return_extension: Option<crate::ParameterExtension>,
    calling_convention: crate::CallingConvention,
    fast_math: u8,
    no_inline: bool,
}

struct OpData<'a> {
    flags: Cell<u64>,
    call: Option<&'a Cell<CallData<'a>>>,
    operand_count: usize,
    symbol: Cell<Option<crate::Symbol<'a>>>,
    block: Cell<BlockRef<'a>>,
    kind: OpKind<'a>,
}

/// The instruction or block terminator that owns an operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum User<'a> {
    Op(Op<'a>),
    Terminator(BlockRef<'a>),
}

impl<'a> User<'a> {
    pub fn block(self) -> BlockRef<'a> {
        match self {
            Self::Op(op) => op.block(),
            Self::Terminator(block) => block,
        }
    }
}

// Both allocations leave bit zero free. Only block pointers carry the tag.
const _: () = assert!(align_of::<OpNode>() >= 2 && align_of::<BlockData>() >= 2);

#[repr(transparent)]
#[derive(Clone, Copy)]
struct TaggedUser<'a>(NonNull<()>, PhantomData<User<'a>>);

impl<'a> TaggedUser<'a> {
    fn new(user: User<'a>) -> Self {
        let ptr = match user {
            User::Op(op) => op.0.cast(),
            User::Terminator(block) => block.0.map_addr(|addr| addr | 1).cast(),
        };
        Self(ptr, PhantomData)
    }

    fn get(self) -> User<'a> {
        if self.0.addr().get() & 1 == 0 {
            User::Op(Op(self.0.cast()))
        } else {
            let ptr = self
                .0
                .map_addr(|addr| NonZeroUsize::new(addr.get() & !1).unwrap());
            User::Terminator(BlockRef(ptr.cast()))
        }
    }
}

struct UseData<'a> {
    owner: TaggedUser<'a>,
    value: Cell<Value<'a>>,
    next: Link<'a>,
    prev_link: Cell<Option<NonNull<Link<'a>>>>,
}

impl<'a> UseData<'a> {
    fn new(owner: User<'a>, value: Value<'a>) -> Self {
        Self {
            owner: TaggedUser::new(owner),
            value: Cell::new(value),
            next: Cell::default(),
            prev_link: Cell::default(),
        }
    }
}

const _: () = assert!(align_of::<Type>() >= 2);
const OP_OFFSET: usize = std::mem::offset_of!(OperationStorage, def);
const OPERANDS_OFFSET: usize =
    size_of::<OperationStorage>().next_multiple_of(align_of::<UseData>());
#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<Value>() == 8);
    assert!(size_of::<Option<Value>>() == 8);
    assert!(size_of::<BlockArgument>() == 8);
    assert!(size_of::<OpResult>() == 8);
    assert!(size_of::<Operand>() == 8);
    assert!(size_of::<ValueData>() == 16);
    assert!(size_of::<TaggedUser>() == 8);
    assert!(size_of::<UseData>() == 32);
    assert!(size_of::<ArgumentStorage>() == 40);
};

impl<'a> ValueData<'a> {
    fn new(ty: Ty<'a>, argument: bool) -> Self {
        Self {
            tagged_ty: ty.0.map_addr(|a| a | usize::from(argument)),
            first_use: Cell::new(None),
        }
    }
    fn is_argument(&self) -> bool {
        self.tagged_ty.addr().get() & 1 != 0
    }
    fn ty(&self) -> Ty<'a> {
        Ty(
            self.tagged_ty
                .map_addr(|a| NonZeroUsize::new(a.get() & !1).unwrap()),
            PhantomData,
        )
    }
}

impl<'a> OperationStorage<'a> {
    fn allocate(block: BlockRef<'a>, kind: OpKind<'a>, ty: Ty<'a>, inputs: &[Value<'a>]) -> Op<'a> {
        let ctx = block.context();
        let (layout, tail) = Layout::new::<Self>()
            .extend(Layout::array::<UseData>(inputs.len()).unwrap())
            .unwrap();
        debug_assert_eq!(tail, OPERANDS_OFFSET);
        let base = ctx.arena.alloc_layout(layout.pad_to_align());
        // The C prefix and its aligned tail share one arena allocation.
        unsafe {
            base.cast::<Self>().write(Self {
                data: ValueData::new(ty, false),
                def: Node::new(OpData {
                    flags: Cell::new(0),
                    call: matches!(kind, OpKind::Call(_))
                        .then(|| &*ctx.arena.alloc(Cell::default())),
                    operand_count: inputs.len(),
                    symbol: Cell::default(),
                    block: Cell::new(block),
                    kind,
                }),
            });
            let op = Op(base.byte_add(OP_OFFSET).cast());
            for (index, value) in inputs.iter().copied().enumerate() {
                let operand = Operand(base.byte_add(tail).cast::<UseData>().add(index));
                operand.0.as_ptr().write(UseData::new(User::Op(op), value));
                operand.attach();
            }
            op
        }
    }
    // Only result handles point to the prefix of an operation.
    fn owner(result: OpResult<'a>) -> Op<'a> {
        unsafe { Op(result.0.0.byte_add(OP_OFFSET).cast()) }
    }
    // Every Op points at the embedded def field.
    fn result(op: Op<'a>) -> OpResult<'a> {
        unsafe { OpResult(Value(op.0.byte_sub(OP_OFFSET).cast())) }
    }
    fn operands(op: Op<'a>) -> impl ExactSizeIterator<Item = Operand<'a>> {
        let count = op.node().value().operand_count;
        // Exactly count edges were initialized after this node.
        (0..count).map(move |i| unsafe {
            Operand(
                op.0.byte_add(OPERANDS_OFFSET - OP_OFFSET)
                    .cast::<UseData>()
                    .add(i),
            )
        })
    }
}

impl Context {
    pub fn create_block(&self) -> BlockRef<'_> {
        BlockRef(NonNull::from(self.arena.alloc(BlockData {
            ctx: self,
            terminator: Cell::new(crate::Terminator::Unreachable),
            operations: RefCell::new(SimpleIlist::new(NodeAdapter::new())),
            first_arg: Cell::default(),
            last_arg: Cell::default(),
        })))
    }
}
impl<'a> BlockRef<'a> {
    pub fn terminator(self) -> crate::Terminator<'a, Operand<'a>> {
        self.node().terminator.get()
    }
    /// Replaces the terminator and updates the use lists of its operands.
    ///
    /// Panics if a value or successor belongs to another context or if an input value
    /// is the result of an erased instruction.
    pub fn set_terminator(self, term: crate::Terminator<'a>) {
        let ctx = self.context();
        for edge in term.successor_edges() {
            assert!(std::ptr::eq(ctx, edge.destination.context()));
        }
        for value in term.operands() {
            assert!(std::ptr::eq(ctx, value.block().context()));
            value.assert_live();
        }
        let term = term.map_operands(
            ctx,
            |value| {
                Operand(NonNull::from(
                    ctx.arena.alloc(UseData::new(User::Terminator(self), value)),
                ))
            },
            std::convert::identity,
        );
        self.terminator().operands().for_each(Operand::detach);
        term.operands().for_each(Operand::attach);
        self.node().terminator.set(term);
    }
    pub fn edge(self, arguments: &[Value<'a>]) -> crate::Edge<'a> {
        crate::Edge {
            destination: self,
            arguments: self.context().arena.alloc_slice_copy(arguments),
        }
    }
    pub fn set_switch(
        self,
        value: Value<'a>,
        default: crate::Edge<'a>,
        cases: &[(u128, crate::Edge<'a>)],
    ) {
        self.set_terminator(crate::Terminator::Switch {
            value,
            default,
            cases: self.context().arena.alloc_slice_copy(cases),
        });
    }

    pub(crate) fn context(self) -> &'a Context {
        self.node().ctx
    }
    pub fn arguments(self) -> impl Iterator<Item = BlockArgument<'a>> {
        std::iter::successors(self.node().first_arg.get(), |a| a.node().def.next.get())
    }
    pub fn operations(self) -> impl Iterator<Item = Op<'a>> {
        let first = self.node().operations.borrow().front().map(Op::from_node);
        std::iter::successors(first, |o| o.next())
    }
    pub fn append_argument(self, ty: Ty<'a>) -> BlockArgument<'a> {
        let b = self.node();
        let last = b.last_arg.get();
        let arg = BlockArgument(NonNull::from(b.ctx.arena.alloc(ArgumentStorage {
            data: ValueData::new(ty, true),
            def: ArgumentData {
                block: self,
                index: last.map_or(0, |a| a.index() + 1),
                next: Cell::default(),
            },
        })));
        last.map_or(&b.first_arg, |a| &a.node().def.next)
            .set(Some(arg));
        b.last_arg.set(Some(arg));
        arg
    }
    pub fn append_binary(self, kind: BinOp, lhs: Value<'a>, rhs: Value<'a>) -> Op<'a> {
        assert_eq!(lhs.ty(), rhs.ty());
        self.append(OpKind::Binary(kind), lhs.ty(), &[lhs, rhs])
    }
    pub fn append_fence(self, ordering: FenceOrdering, scope: SyncScope) -> Op<'a> {
        self.append(
            OpKind::Fence(ordering, scope),
            self.node().ctx.void_ty(),
            &[],
        )
    }
    pub fn append_indirect_call(
        self,
        callee: Value<'a>,
        ret: Ty<'a>,
        args: &[Value<'a>],
    ) -> Op<'a> {
        assert!(matches!(callee.ty().as_type(), Type::Pointer(_)));
        let mut operands = Vec::with_capacity(args.len() + 1);
        operands.push(callee);
        operands.extend_from_slice(args);
        self.append(OpKind::Call(Callee::Indirect), ret, &operands)
    }
    pub fn append_call(self, callee: &str, ret: Ty<'a>, args: &[Value<'a>]) -> Op<'a> {
        self.append_symbol_call(self.context().symbol(callee), ret, args)
    }
    pub fn append_symbol_call(
        self,
        callee: crate::Symbol<'a>,
        ret: Ty<'a>,
        args: &[Value<'a>],
    ) -> Op<'a> {
        self.append(OpKind::Call(Callee::Direct(callee)), ret, args)
    }
    pub fn append_gep(
        self,
        element: Ty<'a>,
        base: Value<'a>,
        indices: &[Value<'a>],
        flags: u64,
    ) -> Op<'a> {
        assert!(matches!(base.ty().as_type(), Type::Pointer(_)));
        assert!(
            indices
                .iter()
                .all(|v| matches!(v.ty().as_type(), Type::Integer(_)))
        );
        let mut operands = Vec::with_capacity(1 + indices.len());
        operands.push(base);
        operands.extend_from_slice(indices);
        let op = self.append(OpKind::GetElementPtr(element), base.ty(), &operands);
        op.set_flags(flags);
        op
    }
    pub fn append_alloca(self, element: Ty<'a>, count: Value<'a>, align: u32) -> Op<'a> {
        assert!(matches!(count.ty().as_type(), Type::Integer(_)));
        assert!(align == 0 || align.is_power_of_two());
        self.append(
            OpKind::Alloca { element, align },
            self.node().ctx.ptr_ty(),
            &[count],
        )
    }
    pub fn append_store(
        self,
        ptr: Value<'a>,
        value: Value<'a>,
        align: u32,
        volatile: bool,
    ) -> Op<'a> {
        assert!(matches!(ptr.ty().as_type(), Type::Pointer(_)));
        assert!(align == 0 || align.is_power_of_two());
        self.append(
            OpKind::Store { align, volatile },
            self.node().ctx.void_ty(),
            &[ptr, value],
        )
    }
    pub fn append_shuffle_vector(
        self,
        left: Value<'a>,
        right: Value<'a>,
        mask: Value<'a>,
    ) -> Result<Op<'a>, String> {
        let ty = left.ty();
        // The input context owns the vector node and its element type.
        let Type::FixedVector(input) = (unsafe { ty.0.as_ref() }) else {
            return Err("expected fixed vector".into());
        };
        let mask_ty = mask.ty();
        let Type::FixedVector(indices) = mask_ty.as_type() else {
            return Err("expected vector shuffle mask".into());
        };
        if left.ty() != right.ty()
            || !matches!(indices.elem().as_type(),Type::Integer(i) if i.bits==32)
        {
            return Err("invalid shufflevector types".into());
        }
        let Some(OpKind::Constant(&Constant::Vector(bytes))) =
            mask.get_defining_op().map(|op| op.kind())
        else {
            return Err("unsupported shuffle mask".into());
        };
        if bytes.chunks_exact(4).any(|b| {
            u64::from(u32::from_le_bytes(b.try_into().unwrap())) >= 2 * u64::from(input.len())
        }) {
            return Err("shuffle index outside input vectors".into());
        }
        let result = self.context().fixed_vector_ty(input.elem(), indices.len());
        Ok(self.append(OpKind::ShuffleVector, result, &[left, right, mask]))
    }
    pub fn append_insert_element(
        self,
        vector: Value<'a>,
        element: Value<'a>,
        index: Value<'a>,
    ) -> Result<Op<'a>, String> {
        let ty = vector.ty();
        if !matches!(ty.as_type(),Type::FixedVector(v) if v.elem()==element.ty())
            || !matches!(index.ty().as_type(), Type::Integer(_))
        {
            return Err("invalid insertelement operands".into());
        }
        Ok(self.append(OpKind::InsertElement, ty, &[vector, element, index]))
    }
    pub fn append_extract_element(
        self,
        vector: Value<'a>,
        index: Value<'a>,
    ) -> Result<Op<'a>, String> {
        let ty = vector.ty();
        // Element handles are bounded by the context owning the vector type.
        let Type::FixedVector(v) = (unsafe { ty.0.as_ref() }) else {
            return Err("expected fixed vector".into());
        };
        if !matches!(index.ty().as_type(), Type::Integer(_)) {
            return Err("expected integer lane index".into());
        }
        Ok(self.append(OpKind::ExtractElement, v.elem(), &[vector, index]))
    }
    pub fn append_extract_value(
        self,
        aggregate: Value<'a>,
        indices: &[u32],
    ) -> Result<Op<'a>, String> {
        let ty = aggregate_field_type(aggregate.ty(), indices)?;
        let path = self.context().arena.alloc_slice_copy(indices);
        Ok(self.append(OpKind::ExtractValue(path), ty, &[aggregate]))
    }
    pub fn append_insert_value(
        self,
        aggregate: Value<'a>,
        value: Value<'a>,
        indices: &[u32],
    ) -> Result<Op<'a>, String> {
        if aggregate_field_type(aggregate.ty(), indices)? != value.ty() {
            return Err("insertvalue field type mismatch".into());
        }
        let path = self.context().arena.alloc_slice_copy(indices);
        Ok(self.append(
            OpKind::InsertValue(path),
            aggregate.ty(),
            &[aggregate, value],
        ))
    }
    pub fn append_cmpxchg(
        self,
        ptr: Value<'a>,
        expected: Value<'a>,
        desired: Value<'a>,
        access: CompareExchange,
    ) -> Op<'a> {
        assert!(
            access.valid()
                && matches!(ptr.ty().as_type(), Type::Pointer(_))
                && expected.ty() == desired.ty()
                && matches!(expected.ty().as_type(), Type::Integer(_) | Type::Pointer(_))
        );
        let ctx = self.context();
        self.append(
            OpKind::CmpXchg(access),
            ctx.struct_ty(&[expected.ty(), ctx.i1_ty()], false),
            &[ptr, expected, desired],
        )
    }
    pub fn append_atomic_rmw(
        self,
        kind: AtomicRmwOp,
        ptr: Value<'a>,
        value: Value<'a>,
        access: AtomicAccess,
    ) -> Op<'a> {
        assert!(
            matches!(ptr.ty().as_type(), Type::Pointer(_))
                && kind.accepts_type(value.ty())
                && access.align.is_power_of_two()
                && access.ordering != AtomicOrdering::Unordered
        );
        self.append(OpKind::AtomicRmw(kind, access), value.ty(), &[ptr, value])
    }
    pub fn append_atomic_load(self, ptr: Value<'a>, ty: Ty<'a>, access: AtomicAccess) -> Op<'a> {
        assert!(
            matches!(ptr.ty().as_type(), Type::Pointer(_))
                && access.align.is_power_of_two()
                && !matches!(
                    access.ordering,
                    AtomicOrdering::Release | AtomicOrdering::AcqRel
                )
        );
        self.append(OpKind::AtomicLoad(access), ty, &[ptr])
    }
    pub fn append_atomic_store(
        self,
        ptr: Value<'a>,
        value: Value<'a>,
        access: AtomicAccess,
    ) -> Op<'a> {
        assert!(
            matches!(ptr.ty().as_type(), Type::Pointer(_))
                && access.align.is_power_of_two()
                && !matches!(
                    access.ordering,
                    AtomicOrdering::Acquire | AtomicOrdering::AcqRel
                )
        );
        self.append(
            OpKind::AtomicStore(access),
            self.node().ctx.void_ty(),
            &[ptr, value],
        )
    }
    pub fn append_load(self, ptr: Value<'a>, ty: Ty<'a>, align: u32, volatile: bool) -> Op<'a> {
        assert!(matches!(ptr.ty().as_type(), Type::Pointer(_)));
        assert!(align == 0 || align.is_power_of_two());
        self.append(OpKind::Load { align, volatile }, ty, &[ptr])
    }
    pub fn append_select(self, condition: Value<'a>, yes: Value<'a>, no: Value<'a>) -> Op<'a> {
        assert!(valid_select_condition(condition.ty(), yes.ty()));
        assert_eq!(yes.ty(), no.ty());
        self.append(OpKind::Select, yes.ty(), &[condition, yes, no])
    }
    pub fn append_fcmp(self, predicate: FloatPredicate, lhs: Value<'a>, rhs: Value<'a>) -> Op<'a> {
        assert_eq!(lhs.ty(), rhs.ty());
        assert!(is_float_or_float_vector(lhs.ty()));
        self.append(
            OpKind::FCmp(predicate),
            self.compare_result_type(lhs.ty()),
            &[lhs, rhs],
        )
    }
    fn compare_result_type(self, ty: Ty<'a>) -> Ty<'a> {
        let ctx = self.context();
        match ty.as_type() {
            Type::FixedVector(v) => ctx.fixed_vector_ty(ctx.i1_ty(), v.len()),
            _ => ctx.i1_ty(),
        }
    }
    pub fn append_icmp(self, predicate: IntPredicate, lhs: Value<'a>, rhs: Value<'a>) -> Op<'a> {
        assert_eq!(lhs.ty(), rhs.ty());
        assert!(valid_icmp_type(lhs.ty()));
        self.append(
            OpKind::ICmp(predicate),
            self.compare_result_type(lhs.ty()),
            &[lhs, rhs],
        )
    }
    pub fn append_fneg(self, input: Value<'a>) -> Op<'a> {
        assert!(is_float_or_float_vector(input.ty()));
        self.append(OpKind::FNeg, input.ty(), &[input])
    }
    pub fn append_freeze(self, input: Value<'a>) -> Op<'a> {
        self.append(OpKind::Freeze, input.ty(), &[input])
    }
    pub fn append_cast(self, kind: CastOp, input: Value<'a>, ty: Ty<'a>) -> Op<'a> {
        self.append(OpKind::Cast(kind), ty, &[input])
    }
    /// Extracts bits starting at the given offset, measured from the least significant bit.
    /// An out-of-range extraction yields poison in the affected scalar or vector lane.
    pub fn append_bit_extract(
        self,
        source: Value<'a>,
        offset: Value<'a>,
        ty: Ty<'a>,
    ) -> Result<Op<'a>, String> {
        if !valid_byte_range_types(source.ty(), ty, offset.ty()) {
            return Err("invalid bitextract types".into());
        }
        Ok(self.append(OpKind::BitExtract, ty, &[source, offset]))
    }
    /// Replaces bits starting at the given offset, measured from the least significant bit.
    /// An out-of-range insertion yields poison in the affected scalar or vector lane.
    pub fn append_bit_insert(
        self,
        base: Value<'a>,
        value: Value<'a>,
        offset: Value<'a>,
    ) -> Result<Op<'a>, String> {
        let ty = base.ty();
        if !valid_byte_range_types(ty, value.ty(), offset.ty()) {
            return Err("invalid bitinsert types".into());
        }
        Ok(self.append(OpKind::BitInsert, ty, &[base, value, offset]))
    }
    pub fn append_constant(self, ty: Ty<'a>, constant: Constant<'_>) -> Op<'a> {
        self.insert_constant(ty, constant, None)
    }
    fn own_constant(self, ty: Ty<'a>, constant: Constant<'_>) -> Constant<'a> {
        let ctx = self.node().ctx;
        match (ty.as_type(), constant) {
            (_, Constant::Aggregate(parts)) => {
                let fields = aggregate_fields(ty, parts.len()).expect("invalid aggregate");
                let owned = fields
                    .into_iter()
                    .zip(parts)
                    .map(|(field, &part)| self.own_constant(field, part))
                    .collect::<Vec<_>>();
                Constant::Aggregate(ctx.arena.alloc_slice_copy(&owned))
            }
            (_, Constant::Poison) => Constant::Poison,
            (_, Constant::Undef) => Constant::Undef,
            (Type::Pointer(_), Constant::GlobalAddress(name)) => {
                Constant::GlobalAddress(ctx.symbol(name.as_str()))
            }
            (Type::Pointer(_), Constant::NullPointer) => Constant::NullPointer,
            (Type::Integer(i), Constant::Integer(bytes)) => {
                assert_eq!(bytes.len(), i.bits.div_ceil(8) as usize);
                let rem = i.bits % 8;
                assert!(rem == 0 || bytes[bytes.len() - 1] >> rem == 0);
                Constant::Integer(ctx.arena.alloc_slice_copy(bytes))
            }
            (node, Constant::AggregateZero)
                if matches!(node, Type::Array(_)) || node.record_packing().is_some() =>
            {
                Constant::AggregateZero
            }
            (Type::Array(_), Constant::ByteArray(bytes)) => {
                assert_eq!(
                    array_data_layout(ty).map(|(_, size)| size),
                    Some(bytes.len())
                );
                Constant::ByteArray(ctx.arena.alloc_slice_copy(bytes))
            }
            (Type::Float, Constant::Float(bits)) => Constant::Float(bits),
            (Type::Double, Constant::Double(bits)) => Constant::Double(bits),
            (Type::FixedVector(v), Constant::Vector(bytes)) => {
                let bits = scalar_bits(v.elem()).expect("expected numeric lanes");
                let stride = bits.div_ceil(8) as usize;
                assert_eq!(bytes.len(), stride * v.len() as usize);
                if bits % 8 != 0 {
                    assert!(
                        bytes
                            .chunks_exact(stride)
                            .all(|b| b[stride - 1] >> (bits % 8) == 0)
                    );
                }
                Constant::Vector(ctx.arena.alloc_slice_copy(bytes))
            }
            _ => panic!("constant type mismatch"),
        }
    }
    pub(crate) fn insert_constant(
        self,
        ty: Ty<'a>,
        constant: Constant<'_>,
        before: Option<Op<'a>>,
    ) -> Op<'a> {
        let owned = self.own_constant(ty, constant);
        self.insert(
            OpKind::Constant(self.context().arena.alloc(owned)),
            ty,
            &[],
            before,
        )
    }
    pub(crate) fn append(self, kind: OpKind<'a>, ty: Ty<'a>, inputs: &[Value<'a>]) -> Op<'a> {
        self.insert(kind, ty, inputs, None)
    }
    fn insert(
        self,
        kind: OpKind<'a>,
        ty: Ty<'a>,
        inputs: &[Value<'a>],
        before: Option<Op<'a>>,
    ) -> Op<'a> {
        assert!(before.is_none_or(|op| op.block() == self && op.is_linked()));
        let b = self.node();
        for v in inputs {
            assert!(std::ptr::eq(b.ctx, v.block().node().ctx));
            v.assert_live();
        }
        let op = OperationStorage::allocate(self, kind, ty, inputs);
        self.insert_unlinked(op, before);
        op
    }

    fn insert_unlinked(self, op: Op<'a>, before: Option<Op<'a>>) {
        unsafe {
            // The node is unlinked and the checked position is linked in this block.
            let mut operations = self.node().operations.borrow_mut();
            match before {
                Some(position) => operations.insert_before_raw(position.0, op.0),
                None => operations.push_back_raw(op.0),
            }
        }
    }
}

impl<'a> Op<'a> {
    pub fn symbol(self) -> Option<crate::Symbol<'a>> {
        self.node().value().symbol.get()
    }
    pub fn set_symbol(self, symbol: Option<crate::Symbol<'a>>) {
        if let Some(name) = symbol {
            assert!(
                !name.is_empty()
                    && !matches!(self.kind(), OpKind::Constant(_))
                    && !matches!(self.result().value().ty().as_type(), Type::Void)
            );
        }
        self.node().value().symbol.set(symbol)
    }
    pub fn callee(self) -> Option<&'a str> {
        match self.kind() {
            OpKind::Call(Callee::Direct(s)) => Some(s.as_str()),
            _ => None,
        }
    }
    fn from_node(node: &OpNode<'a>) -> Self {
        Self(NonNull::from(node))
    }
    pub fn return_extension(self) -> Option<crate::ParameterExtension> {
        self.call_data().return_extension
    }
    pub(crate) fn set_return_extension(self, extension: Option<crate::ParameterExtension>) {
        self.call_cell().set(CallData {
            return_extension: extension,
            ..self.call_data()
        });
    }

    pub(crate) fn call_data(self) -> CallData<'a> {
        self.node().value().call.map(Cell::get).unwrap_or_default()
    }
    fn call_cell(self) -> &'a Cell<CallData<'a>> {
        self.node().value().call.expect("expected call")
    }
    pub fn result(self) -> OpResult<'a> {
        OperationStorage::result(self)
    }
    pub fn block(self) -> BlockRef<'a> {
        self.node().value().block.get()
    }
    /// LLVM call fast-math bits, independent of tail-call markers.
    pub fn call_fast_math(self) -> u8 {
        self.call_data().fast_math
    }
    pub fn set_call_fast_math(self, flags: u8) {
        self.call_cell().set(CallData {
            fast_math: flags,
            ..self.call_data()
        });
    }
    pub fn calling_convention(self) -> crate::CallingConvention {
        self.call_data().calling_convention
    }
    pub fn set_calling_convention(self, cc: crate::CallingConvention) {
        self.call_cell().set(CallData {
            calling_convention: cc,
            ..self.call_data()
        });
    }
    pub fn no_inline(self) -> bool {
        self.call_data().no_inline
    }
    pub(crate) fn set_no_inline(self, value: bool) {
        self.call_cell().set(CallData {
            no_inline: value,
            ..self.call_data()
        });
    }
    pub fn tail_call_kind(self) -> TailCallKind {
        if !matches!(self.kind(), OpKind::Call(_)) {
            return TailCallKind::None;
        }
        match self.flags() {
            1 => TailCallKind::Tail,
            16385 => TailCallKind::MustTail,
            65536 => TailCallKind::NoTail,
            _ => TailCallKind::None,
        }
    }
    pub fn set_tail_call_kind(self, kind: TailCallKind) {
        assert!(matches!(self.kind(), OpKind::Call(_)));
        self.set_flags(kind as u64);
    }
    /// Number of fixed arguments before the variadic arguments of a call.
    pub fn variadic_fixed_count(self) -> Option<usize> {
        self.call_data().variadic_fixed_count
    }
    pub fn set_indirect_variadic(self, fixed_count: usize) {
        assert_eq!(self.kind(), OpKind::Call(Callee::Indirect));
        self.set_variadic_fixed_count(fixed_count);
    }
    pub fn set_variadic_fixed_count(self, fixed_count: usize) {
        assert!(matches!(self.kind(), OpKind::Call(_)));
        let target = usize::from(self.kind() == OpKind::Call(Callee::Indirect));
        assert!(fixed_count <= self.operands().count() - target);
        self.call_cell().set(CallData {
            variadic_fixed_count: Some(fixed_count),
            ..self.call_data()
        });
    }
    pub fn argument_extensions(self) -> &'a [(usize, crate::ParameterExtension)] {
        self.call_data().extensions
    }
    pub(crate) fn set_argument_extensions(
        self,
        extensions: &'a [(usize, crate::ParameterExtension)],
    ) {
        self.call_cell().set(CallData {
            extensions,
            ..self.call_data()
        });
    }
    pub(crate) fn copy_attributes_from(self, source: Op<'a>) {
        self.set_symbol(source.symbol());
        self.set_flags(source.flags());
        if let (Some(dst), Some(src)) = (self.node().value().call, source.node().value().call) {
            dst.set(src.get());
        }
    }
    pub fn flags(self) -> u64 {
        self.node().value().flags.get()
    }
    pub(crate) fn set_flags(self, flags: u64) {
        self.node().value().flags.set(flags);
    }
    pub fn kind(self) -> OpKind<'a> {
        self.node().value().kind
    }
    fn is_linked(self) -> bool {
        let list = self.block().node().operations.borrow();
        !list.can_insert(self.node())
    }

    /// Erases this instruction from its block and detaches its operands from their use lists.
    /// Its storage remains in the context arena. Its result cannot be used as an input.
    ///
    /// # Panics
    /// Panics if the result has uses or the instruction has already been erased.
    pub fn erase(self) {
        assert!(
            self.result().value().use_empty(),
            "instruction result still has uses"
        );
        self.unlink();
        self.detach_operands();
    }

    pub(crate) fn detach_operands(self) {
        self.operands().for_each(Operand::detach);
    }

    pub(crate) fn unlink(self) {
        let mut list = self.block().node().operations.borrow_mut();
        assert!(
            !list.can_insert(self.node()),
            "instruction is already erased"
        );
        // A linked instruction belongs to the block recorded on the node.
        unsafe { list.remove_raw(self.0) };
    }

    /// Relocates an instruction, preserving its result and operand handles.
    /// The caller must preserve SSA dominance for the instruction and its users.
    pub(crate) fn move_before(self, block: BlockRef<'a>, before: Option<Op<'a>>) {
        assert!(std::ptr::eq(self.block().context(), block.context()));
        assert!(before.is_none_or(|op| op != self && op.block() == block && op.is_linked()));
        self.unlink();
        self.node().value().block.set(block);
        block.insert_unlinked(self, before);
    }

    pub fn previous(self) -> Option<Self> {
        let list = self.block().node().operations.borrow();
        if list.can_insert(self.node()) {
            return None;
        }
        // A linked instruction belongs to the block recorded on the node.
        unsafe { list.prev(self.0) }.map(Self::from_node)
    }
    pub fn next(self) -> Option<Self> {
        let list = self.block().node().operations.borrow();
        if list.can_insert(self.node()) {
            return None;
        }
        // A linked instruction belongs to the block recorded on the node.
        unsafe { list.next(self.0) }.map(Self::from_node)
    }
    pub fn operands(self) -> impl ExactSizeIterator<Item = Operand<'a>> {
        OperationStorage::operands(self)
    }
}

impl<'a> Value<'a> {
    pub(crate) fn identity(self) -> usize {
        self.0.addr().get()
    }
    #[inline]
    pub fn ty(self) -> Ty<'a> {
        self.node().ty()
    }
    #[inline]
    pub fn def(self) -> ValueDef<'a> {
        if self.node().is_argument() {
            ValueDef::Argument(BlockArgument(self.0.cast()))
        } else {
            ValueDef::Result(OpResult(self))
        }
    }
    pub fn get_defining_op(self) -> Option<Op<'a>> {
        match self.def() {
            ValueDef::Argument(_) => None,
            ValueDef::Result(r) => Some(r.owner()),
        }
    }
    pub fn block(self) -> BlockRef<'a> {
        match self.def() {
            ValueDef::Argument(a) => a.block(),
            ValueDef::Result(r) => r.owner().block(),
        }
    }
    pub fn use_empty(self) -> bool {
        self.node().first_use.get().is_none()
    }
    pub fn uses(self) -> impl Iterator<Item = Operand<'a>> {
        std::iter::successors(self.node().first_use.get(), |u| u.node().next.get())
    }

    /// Replaces every use of this value, including uses in terminators.
    /// Replacing a value with itself leaves its uses unchanged.
    /// The caller must ensure `replacement` dominates the rewritten uses.
    ///
    /// # Panics
    /// Panics if `replacement` has a different type, belongs to another context,
    /// or is the result of an erased instruction.
    pub fn replace_all_uses_with(self, replacement: Self) {
        if self == replacement {
            return;
        }
        self.assert_compatible_replacement(replacement);
        let head = &self.node().first_use;
        while let Some(operand) = head.get() {
            operand.relink(replacement);
        }
    }

    fn assert_compatible_replacement(self, replacement: Self) {
        assert_eq!(self.ty(), replacement.ty());
        assert!(std::ptr::eq(
            self.block().context(),
            replacement.block().context()
        ));
        replacement.assert_live();
    }

    fn assert_live(self) {
        if let Some(op) = self.get_defining_op() {
            assert!(
                op.is_linked(),
                "cannot use the result of an erased instruction"
            );
        }
    }
}
impl<'a> BlockArgument<'a> {
    pub fn ty(self) -> Ty<'a> {
        self.value().ty()
    }
    pub fn value(self) -> Value<'a> {
        self.into()
    }
    pub fn index(self) -> usize {
        self.node().def.index
    }
    pub fn block(self) -> BlockRef<'a> {
        self.node().def.block
    }
}
impl<'a> OpResult<'a> {
    pub fn value(self) -> Value<'a> {
        self.0
    }
    pub fn owner(self) -> Op<'a> {
        OperationStorage::owner(self)
    }
}

impl<'a> From<BlockArgument<'a>> for Value<'a> {
    fn from(arg: BlockArgument<'a>) -> Self {
        Self(arg.0.cast())
    }
}
impl<'a> From<OpResult<'a>> for Value<'a> {
    fn from(result: OpResult<'a>) -> Self {
        result.0
    }
}

impl<'a> Operand<'a> {
    pub fn owner(self) -> User<'a> {
        self.node().owner.get()
    }
    pub fn value(self) -> Value<'a> {
        self.node().value.get()
    }
    fn attach(self) {
        let n = self.node();
        debug_assert!(n.prev_link.get().is_none());
        let head = &self.value().node().first_use;
        let next = head.replace(Some(self));
        n.next.set(next);
        n.prev_link.set(Some(NonNull::from(head)));
        if let Some(next) = next {
            next.node().prev_link.set(Some(NonNull::from(&n.next)));
        }
    }
    fn detach(self) {
        let n = self.node();
        let prev = n.prev_link.take().expect("operand is detached");
        let next = n.next.take();
        // An attached operand points to the value's head or the predecessor's next cell.
        unsafe {
            prev.as_ref().set(next);
        }
        if let Some(next) = next {
            next.node().prev_link.set(Some(prev));
        }
    }
    /// Replaces the referenced value.
    ///
    /// Panics if this operand belongs to a replaced terminator or erased instruction.
    /// The replacement must have the same type, belong to the same context, and
    /// come from a block argument or a live instruction.
    pub fn set(self, value: Value<'a>) {
        assert!(self.node().prev_link.get().is_some(), "operand is detached");
        let old = self.value();
        if old == value {
            return;
        }
        old.assert_compatible_replacement(value);
        self.relink(value);
    }

    fn relink(self, value: Value<'a>) {
        self.detach();
        self.node().value.set(value);
        self.attach();
    }
}

pub(crate) fn scalar_bits(ty: Ty) -> Option<u32> {
    match ty.as_type() {
        Type::Integer(i) => Some(i.bits),
        Type::Float => Some(32),
        Type::Double => Some(64),
        _ => None,
    }
}

pub(crate) fn array_data_layout(ty: Ty) -> Option<(usize, usize)> {
    let Type::Array(array) = ty.as_type() else {
        return None;
    };
    let width = scalar_bits(unsafe { array.elem() })?;
    if !matches!(width, 8 | 16 | 32 | 64) {
        return None;
    }
    let stride = (width / 8) as usize;
    Some((
        stride,
        usize::try_from(array.len()).ok()?.checked_mul(stride)?,
    ))
}

pub(crate) fn aggregate_fields(ty: Ty, count: usize) -> Result<Vec<Ty>, String> {
    // The canonical type and its children live in the same context.
    match unsafe { ty.0.as_ref() } {
        Type::FixedVector(v) if v.len() as usize == count => Ok(vec![v.elem(); count]),
        Type::Array(a) if a.len() == count as u64 => Ok(vec![unsafe { a.elem() }; count]),
        node if node.record_packing().is_some() && node.tail().len() == count => {
            Ok(node.tail().to_vec())
        }
        _ => Err("aggregate field count mismatch".into()),
    }
}

fn aggregate_field_type<'a>(mut ty: Ty<'a>, indices: &[u32]) -> Result<Ty<'a>, String> {
    if indices.is_empty() {
        return Err("aggregate needs a field index".into());
    }
    for &index in indices {
        // Each node and its child types outlive the aggregate value.
        let node = unsafe { ty.0.as_ref() };
        ty = match node {
            Type::Array(a) if u64::from(index) < a.len() => unsafe { a.elem() },
            Type::Struct(_) | Type::Named(_) if node.record_packing().is_some() => *node
                .tail()
                .get(index as usize)
                .ok_or("aggregate field outside struct")?,
            _ => return Err("invalid aggregate index".into()),
        };
    }
    Ok(ty)
}

fn valid_byte_range_types(byte: Ty, value: Ty, offset: Ty) -> bool {
    fn lane_type<'a>(ty: &'a Ty<'a>) -> (Ty<'a>, Option<u32>) {
        match ty.as_type() {
            Type::FixedVector(vector) => (vector.elem(), Some(vector.len())),
            _ => (*ty, None),
        }
    }

    let (byte, byte_lanes) = lane_type(&byte);
    let (value, value_lanes) = lane_type(&value);
    let (offset, offset_lanes) = lane_type(&offset);
    byte_lanes == value_lanes
        && byte_lanes == offset_lanes
        && matches!(byte.as_type(), Type::Byte(_))
        && matches!(
            value.as_type(),
            Type::Byte(_) | Type::Integer(_) | Type::Float | Type::Double | Type::Pointer(_)
        )
        && matches!(offset.as_type(), Type::Integer(i) if i.bits == 32)
}

pub(crate) fn is_float_or_float_vector(ty: Ty) -> bool {
    match ty.as_type() {
        Type::Float | Type::Double => true,
        Type::FixedVector(v) => matches!(v.elem().as_type(), Type::Float | Type::Double),
        _ => false,
    }
}

pub(crate) fn valid_select_condition(mask: Ty, result: Ty) -> bool {
    match mask.as_type() {
        Type::Integer(i) => i.bits == 1,
        Type::FixedVector(v) => {
            matches!(v.elem().as_type(),Type::Integer(i) if i.bits==1)
                && matches!(result.as_type(),Type::FixedVector(r) if r.len()==v.len())
        }
        _ => false,
    }
}

pub(crate) fn valid_icmp_type(ty: Ty) -> bool {
    match ty.as_type() {
        Type::Integer(_) | Type::Pointer(_) => true,
        Type::FixedVector(v) => matches!(v.elem().as_type(), Type::Integer(_) | Type::Pointer(_)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pin_init::PtrPinWith;

    #[test]
    fn byte_range_operations_require_matching_lane_shapes() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let block = ctx.create_block();
        let byte_ty = ctx.byte_ty(32);
        let byte = block.append_argument(byte_ty).value();
        let offset = block.append_argument(ctx.i32_ty()).value();
        let extracted = block.append_bit_extract(byte, offset, ctx.i8_ty()).unwrap();
        let inserted = block
            .append_bit_insert(byte, extracted.result().value(), offset)
            .unwrap();
        assert!(matches!(extracted.kind(), OpKind::BitExtract));
        assert!(matches!(inserted.kind(), OpKind::BitInsert));
        assert_eq!(inserted.result().value().ty(), byte_ty);

        let bytes = block
            .append_argument(ctx.fixed_vector_ty(byte_ty, 1))
            .value();
        let offsets = block
            .append_argument(ctx.fixed_vector_ty(ctx.i32_ty(), 1))
            .value();
        let result = ctx.fixed_vector_ty(ctx.i8_ty(), 1);
        assert!(block.append_bit_extract(bytes, offset, result).is_err());
        assert!(
            block
                .append_bit_extract(byte, offsets, ctx.i8_ty())
                .is_err()
        );
        let extracted = block.append_bit_extract(bytes, offsets, result).unwrap();
        assert_eq!(extracted.result().value().ty(), result);
        assert!(
            block
                .append_bit_insert(bytes, extracted.result().value(), offsets)
                .is_ok()
        );
    }

    #[test]
    fn intrusive_operation_order() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let mut module = ctx.create_module("test");
        assert_eq!(module.name(), "test");
        assert!(module.functions().next().is_none());
        let block = module.append_function("f", ctx.void_ty()).unwrap().entry();
        let other = module.append_function("g", ctx.void_ty()).unwrap().entry();
        assert_eq!(
            module
                .functions()
                .map(|f| (f.name(), f.entry()))
                .collect::<Vec<_>>(),
            [("f", block), ("g", other)]
        );
        let ty = ctx.i32_ty();
        let last = block.append_constant(ty, Constant::Undef);
        let first = block.insert_constant(ty, Constant::Poison, Some(last));
        let middle = block.insert_constant(ty, Constant::Undef, Some(last));
        assert_eq!(
            block.operations().collect::<Vec<_>>(),
            [first, middle, last]
        );
        assert_eq!(first.previous(), None);
        assert_eq!(last.previous(), Some(middle));
        assert_eq!(middle.previous(), Some(first));
        assert_eq!(last.next(), None);
        assert!(other.operations().next().is_none());
    }
}

#[cfg(test)]
mod layout_tests {
    use super::*;
    use pin_init::PtrPinWith;

    #[test]
    fn storage_layout() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let b = ctx.create_block();
        let a = b.append_argument(ctx.i32_ty()).value();
        let op = b.append_binary(BinOp::Add, a, a);
        let base = op.result().value().0.addr().get();
        assert_eq!(base % align_of::<OperationStorage>(), 0);
        assert_eq!(a.0.addr().get() % align_of::<ArgumentStorage>(), 0);
        assert_eq!(
            op.0.addr().get() - base,
            size_of::<ValueData>().next_multiple_of(align_of::<OpNode>())
        );
        let (_, tail) = Layout::new::<OperationStorage>()
            .extend(Layout::array::<UseData>(2).unwrap())
            .unwrap();
        for (i, u) in op.operands().enumerate() {
            assert_eq!(u.0.addr().get() % align_of::<UseData>(), 0);
            assert_eq!(u.0.addr().get() - base, tail + i * size_of::<UseData>());
        }
    }

    #[test]
    fn definitions_and_repeated_uses() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let b = ctx.create_block();
        let ty = ctx.i32_ty();
        let arg = b.append_argument(ty);
        let a = Value::from(arg);
        let producer = b.append_constant(ty, Constant::Undef);
        let r = Value::from(producer.result());
        assert_eq!(a, arg.value());
        assert_eq!(r, producer.result().value());
        assert_eq!(a.def(), ValueDef::Argument(arg));
        assert_eq!(r.def(), ValueDef::Result(producer.result()));
        assert_eq!(a.get_defining_op(), None);
        assert_eq!(r.get_defining_op(), Some(producer));
        for v in [a, r] {
            assert_eq!(v.block(), b);
            assert_eq!(v.ty(), ty);
        }
        let pair = b.append_binary(BinOp::Add, a, a);
        let third = b.append_freeze(a).operands().next().unwrap();
        let [x, y] = pair.operands().collect::<Vec<_>>().try_into().unwrap();
        assert_eq!(a.uses().collect::<Vec<_>>(), [third, y, x]);
        assert_eq!(x.owner(), User::Op(pair));
        assert_eq!(x.owner().block(), b);
        let term = User::Terminator(b);
        assert_eq!(TaggedUser::new(term).get(), term);
        assert_eq!(term.block(), b);
        y.set(r);
        assert_eq!(a.uses().collect::<Vec<_>>(), [third, x]);
        x.set(r);
        third.set(r);
        assert!(a.use_empty());
        assert_eq!(r.uses().collect::<Vec<_>>(), [third, x, y]);
        third.set(a);
        assert_eq!(r.uses().collect::<Vec<_>>(), [x, y]);
        assert_eq!(a.uses().collect::<Vec<_>>(), [third]);
    }

    #[test]
    fn erase_unlinks_instruction_and_all_its_operands() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let block = ctx.create_block();
        let ty = ctx.i32_ty();
        let lhs = block.append_argument(ty).value();
        let rhs = block.append_argument(ty).value();
        let first = block.append_freeze(lhs);
        let erased = block.append_call("f", ctx.void_ty(), &[lhs, lhs, rhs]);
        let last = block.append_freeze(lhs);

        erased.erase();
        assert!(block.operations().eq([first, last]));
        assert_eq!(first.next(), Some(last));
        assert_eq!(last.previous(), Some(first));
        assert_eq!(erased.previous(), None);
        assert_eq!(erased.next(), None);
        assert!(lhs.uses().eq(last.operands().chain(first.operands())));
        assert!(rhs.use_empty());

        first.erase();
        assert_eq!(last.previous(), None);
        last.erase();
        assert!(block.operations().next().is_none());
        assert!(lhs.use_empty());
    }

    #[test]
    fn erase_checks_result_uses_before_mutating() {
        use crate::Terminator;
        use std::panic::{AssertUnwindSafe, catch_unwind};

        let ctx = Box::pin_with(Context::new()).unwrap();
        let block = ctx.create_block();
        let input = block.append_argument(ctx.i32_ty()).value();
        let producer = block.append_freeze(input);
        let result = producer.result().value();
        let consumer = block.append_freeze(result);
        block.set_terminator(Terminator::Return(Some(result)));

        assert!(catch_unwind(AssertUnwindSafe(|| producer.erase())).is_err());
        assert!(block.operations().eq([producer, consumer]));
        assert!(input.uses().eq(producer.operands()));
        assert_eq!(result.uses().count(), 2);

        consumer.erase();
        assert!(catch_unwind(AssertUnwindSafe(|| producer.erase())).is_err());
        assert!(block.operations().eq([producer]));
        assert!(input.uses().eq(producer.operands()));
        assert_eq!(result.uses().count(), 1);

        block.set_terminator(Terminator::Return(None));
        producer.erase();
        assert!(input.use_empty());
        assert!(block.operations().next().is_none());
    }

    #[test]
    fn erased_instruction_handles_cannot_change_links() {
        use crate::Terminator;
        use std::panic::{AssertUnwindSafe, catch_unwind};

        let ctx = Box::pin_with(Context::new()).unwrap();
        let block = ctx.create_block();
        let ty = ctx.i32_ty();
        let input = block.append_argument(ty).value();
        let erased = block.append_freeze(input);
        let detached = erased.operands().next().unwrap();
        let result = erased.result().value();
        let live = block.append_freeze(input);
        let attached = live.operands().next().unwrap();
        erased.erase();

        let edits: [&dyn Fn(); 7] = [
            &|| erased.erase(),
            &|| detached.set(input),
            &|| attached.set(result),
            &|| input.replace_all_uses_with(result),
            &|| block.set_terminator(Terminator::Return(Some(result))),
            &|| {
                block.insert_constant(ty, Constant::Undef, Some(erased));
            },
            &|| {
                block.append_freeze(result);
            },
        ];
        for edit in edits {
            assert!(catch_unwind(AssertUnwindSafe(edit)).is_err());
        }
        assert!(block.operations().eq([live]));
        assert!(input.uses().eq([attached]));
        assert!(result.use_empty());
        assert!(matches!(block.terminator(), Terminator::Unreachable));
    }

    #[test]
    fn replace_all_uses_relinks_operations_and_terminators() {
        use crate::Terminator;

        let ctx = Box::pin_with(Context::new()).unwrap();
        let entry = ctx.create_block();
        let exit = ctx.create_block();
        let ty = ctx.i32_ty();
        let original = entry.append_argument(ty).value();
        let replacement = entry.append_argument(ty).value();
        exit.append_argument(ty);
        let pair = entry.append_binary(BinOp::Add, original, original);
        let existing = entry.append_freeze(replacement).operands().next().unwrap();
        entry.set_terminator(Terminator::Branch(exit.edge(&[original])));
        exit.set_terminator(Terminator::Return(Some(original)));

        original.replace_all_uses_with(original);
        assert_eq!(original.uses().count(), 4);

        original.replace_all_uses_with(replacement);
        original.replace_all_uses_with(replacement);
        assert!(original.use_empty());
        assert!(
            pair.operands()
                .all(|operand| operand.value() == replacement)
        );
        assert_eq!(
            entry.terminator().successor(0).unwrap().arguments[0].value(),
            replacement
        );
        assert!(
            matches!(exit.terminator(), Terminator::Return(Some(operand)) if operand.value() == replacement)
        );
        assert_eq!(replacement.uses().count(), 5);

        entry.set_terminator(Terminator::Unreachable);
        exit.set_terminator(Terminator::Unreachable);
        assert_eq!(replacement.uses().count(), 3);
        existing.set(original);
        assert_eq!(original.uses().collect::<Vec<_>>(), [existing]);
        assert_eq!(replacement.uses().count(), 2);
    }

    #[test]
    fn replace_all_uses_rejects_incompatible_values() {
        use std::panic::{AssertUnwindSafe, catch_unwind};

        let ctx = Box::pin_with(Context::new()).unwrap();
        let other_ctx = Box::pin_with(Context::new()).unwrap();
        let block = ctx.create_block();
        let ty = ctx.i32_ty();
        let original = block.append_argument(ty).value();
        let different_type = block.append_argument(ctx.i64_ty()).value();
        let different_context = other_ctx.create_block().append_argument(ty).value();
        let operand = block.append_freeze(original).operands().next().unwrap();

        for replacement in [different_type, different_context] {
            let update = catch_unwind(AssertUnwindSafe(|| {
                original.replace_all_uses_with(replacement);
            }));
            assert!(update.is_err());
            assert_eq!(operand.value(), original);
            assert_eq!(original.uses().collect::<Vec<_>>(), [operand]);
            assert!(replacement.use_empty());
        }
    }

    #[test]
    fn call_attributes_are_local_to_each_node() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let block = ctx.create_block();
        let ty = ctx.i32_ty();
        let arg = block.append_argument(ty).value();
        let original = block.append_call("f", ty, &[arg]);
        original.set_variadic_fixed_count(1);
        original.set_no_inline(true);
        let copy = block.append(original.kind(), ty, &[arg]);
        assert!(!copy.no_inline());
        copy.copy_attributes_from(original);
        assert!(copy.no_inline());
        copy.set_variadic_fixed_count(0);
        copy.set_no_inline(false);
        assert_eq!(original.variadic_fixed_count(), Some(1));
        assert!(original.no_inline());
        assert_eq!(original.result().owner(), original);
        assert_eq!(copy.kind(), original.kind());
        assert!(
            block
                .append_binary(BinOp::Add, arg, arg)
                .node()
                .value()
                .call
                .is_none()
        );
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn common_node_size_budget() {
        assert!(size_of::<OpKind>() <= 24);
        assert!(size_of::<OpData>() <= 64);
        assert!(OPERANDS_OFFSET <= 96);
    }
}
