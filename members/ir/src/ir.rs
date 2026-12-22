pub mod globals;
pub mod ops;

use std::ptr::NonNull;

use vanad_support::trailing::{Trailing, slice_from};

/// Handle to an interned type. Its pointer is valid while the owning context lives.
///
#[doc = include_str!("../tests/ty_lifetime.md")]
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ty<'ctx>(
    pub(crate) NonNull<Type<'ctx>>,
    pub(crate) std::marker::PhantomData<&'ctx ()>,
);

impl<'ctx> Ty<'ctx> {
    /// Borrows the canonical node for the lifetime of its owning context.
    ///
    /// ```
    /// use ir::Context;
    /// use pin_init::PtrPinWith;
    /// let ctx = Box::pin_with(Context::new()).unwrap();
    /// let word = ctx.i32_ty();
    /// let same = ctx.integer_ty(32);
    /// assert!(std::ptr::eq(word.as_type(), same.as_type()));
    /// ```
    pub fn as_type(&'ctx self) -> &'ctx Type<'ctx> {
        // Constructors bind the handle to the lifetimes of the node and its children.
        unsafe { self.0.as_ref() }
    }
}

/// An immutable type node owned by a context.
///
/// ```
/// use ir::Context;
/// use pin_init::PtrPinWith;
/// let ctx = Box::pin_with(Context::new()).unwrap();
/// let word = ctx.integer_ty(32);
/// assert!(word.as_type().tail().is_empty());
/// ```
#[derive(Debug)]
pub enum Type<'ctx> {
    Void,
    Float,
    Double,
    Label,
    Integer(IntegerType),
    // unsupported
    Byte(IntegerType),
    Metadata,
    Pointer(PointerType),
    Array(ArrayType<'ctx>),
    FixedVector(FixedVectorType<'ctx>),
    ScalableVector(ScalableVectorType<'ctx>),
    Struct(StructType<'ctx>),
    Named(NamedType<'ctx>),
    Function(FunctionType<'ctx>),
}

#[derive(Debug)]
pub struct IntegerType {
    pub bits: u32,
}
impl IntegerType {
    pub fn bits(&self) -> u32 {
        self.bits
    }
}

#[derive(Debug)]
pub struct PointerType {
    pub addr_space: u32,
}
impl PointerType {
    pub fn addr_space(&self) -> u32 {
        self.addr_space
    }
}

#[derive(Debug)]
pub struct ArrayType<'ctx> {
    pub len: u64,
    pub elem: NonNull<Type<'ctx>>,
}
impl<'ctx> ArrayType<'ctx> {
    pub fn len(&self) -> u64 {
        self.len
    }
    /// # Safety
    /// `self.elem` must be valid for shared access to an initialized
    /// `Type<'ctx>` for the entire lifetime `'ctx`.
    pub unsafe fn elem(&self) -> Ty<'ctx> {
        Ty(self.elem, std::marker::PhantomData)
    }
}

#[derive(Debug)]
pub struct FixedVectorType<'ctx> {
    pub len: u32,
    pub elem: NonNull<Type<'ctx>>,
}
impl<'ctx> FixedVectorType<'ctx> {
    pub fn len(&self) -> u32 {
        self.len
    }
    pub fn elem(&self) -> Ty<'ctx> {
        Ty(self.elem, std::marker::PhantomData)
    }
}

#[derive(Debug)]
pub struct ScalableVectorType<'ctx> {
    pub min_len: u32,
    pub elem: NonNull<Type<'ctx>>,
}
impl<'ctx> ScalableVectorType<'ctx> {
    pub fn min_len(&self) -> u32 {
        self.min_len
    }
    pub fn elem(&self) -> Ty<'ctx> {
        Ty(self.elem, std::marker::PhantomData)
    }
}

#[derive(Debug)]
pub struct StructType<'ctx> {
    pub is_packed: bool,
    pub fields: Trailing<NonNull<Type<'ctx>>, u32>,
}
impl<'ctx> StructType<'ctx> {
    pub fn is_packed(&self) -> bool {
        self.is_packed
    }
}

#[derive(Debug)]
pub struct NamedType<'ctx> {
    pub is_opaque: bool,
    pub name: &'ctx str,
    pub is_packed: bool,
    pub fields: Trailing<NonNull<Type<'ctx>>, u32>,
}
impl<'ctx> NamedType<'ctx> {
    pub fn name(&self) -> &str {
        self.name
    }
    pub fn is_packed(&self) -> bool {
        self.is_packed
    }
}

#[derive(Debug)]
pub struct FunctionType<'ctx> {
    pub ret: NonNull<Type<'ctx>>,
    pub vararg: bool,
    pub args: Trailing<NonNull<Type<'ctx>>, u32>,
}
impl<'ctx> FunctionType<'ctx> {
    pub fn ret(&self) -> Ty<'ctx> {
        Ty(self.ret, std::marker::PhantomData)
    }
    pub fn vararg(&self) -> bool {
        self.vararg
    }
}
impl<'ctx> Type<'ctx> {
    pub(crate) fn record_packing(&self) -> Option<bool> {
        match self {
            Self::Struct(s) => Some(s.is_packed()),
            Self::Named(s) if !s.is_opaque => Some(s.is_packed()),
            _ => None,
        }
    }
    pub fn tail(&self) -> &[Ty<'ctx>] {
        let marker = match self {
            Self::Struct(node) => &node.fields,
            Self::Named(node) => &node.fields,
            Self::Function(node) => &node.args,
            _ => return &[],
        };
        if marker.is_empty() {
            return &[];
        }
        let base = NonNull::<Self>::with_exposed_provenance(NonNull::from(self).addr());
        // `alloc_copy` initializes the tail in the same allocation and
        // exposes the allocation's provenance before the header can be read.
        let pointers = unsafe { slice_from(base, marker) };
        // Ty is transparent over a node pointer; child lifetimes follow the parent.
        unsafe { std::slice::from_raw_parts(pointers.as_ptr().cast(), pointers.len()) }
    }
}
