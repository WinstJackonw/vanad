use std::{
    cell::RefCell,
    convert::Infallible,
    hash::Hash,
    marker::{PhantomData, PhantomPinned},
    ptr::NonNull,
};

use bumpalo::Bump;
use hashbrown::HashMap;
use pin_init::{Init, PinUninit, init_from_closure};
use vanad_support::trailing::alloc_copy_with;

use crate::{
    ir::{
        ArrayType, FixedVectorType, FunctionType, IntegerType, NamedType, PointerType, StructType,
        Ty, Type,
    },
    module::Module,
};

/// Owns canonical IR types and their backing storage.
/// Type pointers returned by this context may only be dereferenced while it is alive.
///
/// Dropping the context while a type handle is still in use fails to compile.
///
/// ```compile_fail,E0505
/// use ir::Context;
/// use pin_init::PtrPinWith;
///
/// let ctx = Box::pin_with(Context::new()).unwrap();
/// let ty = ctx.i32_ty();
/// drop(ctx);
/// ty.as_type();
/// ```
///
/// A composite handle cannot escape the context that supplied its element.
///
/// ```compile_fail,E0597
/// use ir::Context;
/// use pin_init::PtrPinWith;
/// let owner = Box::pin_with(Context::new()).unwrap();
/// let array = {
///     let elements = Box::pin_with(Context::new()).unwrap();
///     owner.array_ty(elements.i32_ty(), 2)
/// };
/// array.as_type();
/// ```
///
/// Copying a field handle out of a struct also preserves the lifetime bound.
///
/// ```compile_fail,E0597
/// use ir::Context;
/// use pin_init::PtrPinWith;
/// let fields = Box::pin_with(Context::new()).unwrap();
/// let field = {
///     let owner = Box::pin_with(Context::new()).unwrap();
///     let record = owner.struct_ty(&[fields.i32_ty()], false);
///     record.as_type().tail()[0]
/// };
/// field.as_type();
/// ```
pub struct Context {
    _pin: PhantomPinned,
    pub(crate) arena: Bump,
    // Type/Context can NOT tell whether a type belongs to a context
    // Rust lifetime checker will check Ty and a Ty can hold a Ty from
    // another context, though it can prevent drop/move. The type pointer
    // will be interned and will dangle.
    // However, The user can not fetch a dangling Ty directly. Even if a
    // new Ty with same address is witnessed via old cache.
    // TODO: The cache can refresh and return a valid Ty to user.
    symbols: RefCell<HashMap<&'static str, NonNull<crate::symbol::SymbolNode<'static>>>>,
    integers: RefCell<HashMap<u32, Node>>,
    bytes: RefCell<HashMap<u32, Node>>,
    pointers: RefCell<HashMap<u32, Node>>,
    arrays: RefCell<HashMap<(Node, u64), Node>>,
    fixed_vectors: RefCell<HashMap<(Node, u32), Node>>,
    named: RefCell<HashMap<&'static str, Node>>,
    structs: RefCell<HashMap<(bool, Box<[Node]>), Node>>,
    functions: RefCell<HashMap<(Node, bool, Box<[Node]>), Node>>,
    void: Type<'static>,
    label: Type<'static>,
    float: Type<'static>,
    double: Type<'static>,
    metadata: Type<'static>,
    i1: Type<'static>,
    i8: Type<'static>,
    i16: Type<'static>,
    i32: Type<'static>,
    i64: Type<'static>,
    i128: Type<'static>,
    ptr: Type<'static>,
}

type Node = NonNull<Type<'static>>;

impl Context {
    /// Returns an initializer for an independent type context.
    ///
    /// ```
    /// use ir::Context;
    /// use pin_init::PtrPinWith;
    /// let ctx = Box::pin_with(Context::new()).unwrap();
    /// let word = ctx.integer_ty(32);
    /// let pair = ctx.array_ty(word, 2);
    /// assert_eq!(pair, ctx.array_ty(word, 2));
    /// ```
    ///
    pub fn new() -> impl Init<Self, Infallible> {
        init_from_closure(|slot: PinUninit<'_, Self>| {
            Ok(slot.init_with_value(Self {
                _pin: PhantomPinned,
                arena: Bump::new(),
                symbols: RefCell::default(),
                integers: RefCell::default(),
                bytes: RefCell::default(),
                pointers: RefCell::default(),
                arrays: RefCell::default(),
                fixed_vectors: RefCell::default(),
                named: RefCell::default(),
                structs: RefCell::default(),
                functions: RefCell::default(),
                void: Type::Void,
                label: Type::Label,
                float: Type::Float,
                double: Type::Double,
                metadata: Type::Metadata,
                i1: Type::Integer(IntegerType { bits: 1 }),
                i8: Type::Integer(IntegerType { bits: 8 }),
                i16: Type::Integer(IntegerType { bits: 16 }),
                i32: Type::Integer(IntegerType { bits: 32 }),
                i64: Type::Integer(IntegerType { bits: 64 }),
                i128: Type::Integer(IntegerType { bits: 128 }),
                ptr: Type::Pointer(PointerType { addr_space: 0 }),
            }))
        })
    }

    pub fn void_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.void))
    }

    pub fn label_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.label))
    }

    pub fn float_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.float))
    }

    pub fn double_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.double))
    }

    pub fn metadata_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.metadata))
    }

    pub fn i1_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.i1))
    }

    pub fn i8_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.i8))
    }

    pub fn i16_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.i16))
    }

    pub fn i32_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.i32))
    }

    pub fn i64_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.i64))
    }

    pub fn i128_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.i128))
    }

    pub fn ptr_ty(&self) -> Ty<'_> {
        self.publish(NonNull::from(&self.ptr))
    }

    fn publish<'slf>(&'slf self, node: NonNull<Type<'slf>>) -> Ty<'slf> {
        Ty(node, PhantomData::<&'slf ()>)
    }

    fn intern<'a, K: Eq + Hash>(
        &'a self,
        map: &RefCell<HashMap<K, Node>>,
        key: K,
        ty: Type<'a>,
    ) -> Ty<'a> {
        let node = *map
            .borrow_mut()
            .entry(key)
            .or_insert_with(|| NonNull::from(self.arena.alloc(ty)).cast());
        self.publish(node)
    }

    pub fn integer_ty(&self, bits: u32) -> Ty<'_> {
        match bits {
            1 => return self.i1_ty(),
            8 => return self.i8_ty(),
            16 => return self.i16_ty(),
            32 => return self.i32_ty(),
            64 => return self.i64_ty(),
            128 => return self.i128_ty(),
            _ => {}
        }
        assert!((1..(1 << 23)).contains(&bits));
        self.intern(&self.integers, bits, Type::Integer(IntegerType { bits }))
    }

    pub fn byte_ty(&self, bits: u32) -> Ty<'_> {
        assert!(bits > 0);
        self.intern(&self.bytes, bits, Type::Byte(IntegerType { bits }))
    }

    pub fn pointer_ty(&self, addr_space: u32) -> Ty<'_> {
        if addr_space == 0 {
            return self.ptr_ty();
        }
        self.intern(
            &self.pointers,
            addr_space,
            Type::Pointer(PointerType { addr_space }),
        )
    }

    pub fn array_ty<'a>(&'a self, elem: Ty<'a>, len: u64) -> Ty<'a> {
        self.intern(
            &self.arrays,
            (elem.0.cast(), len),
            Type::Array(ArrayType { len, elem: elem.0 }),
        )
    }

    pub fn fixed_vector_ty<'a>(&'a self, elem: Ty<'a>, len: u32) -> Ty<'a> {
        assert!(len > 0);
        self.intern(
            &self.fixed_vectors,
            (elem.0.cast(), len),
            Type::FixedVector(FixedVectorType { len, elem: elem.0 }),
        )
    }

    pub fn struct_ty<'a>(&'a self, fields: &[Ty<'a>], is_packed: bool) -> Ty<'a> {
        let key = (is_packed, fields.iter().map(|ty| ty.0.cast()).collect());
        let node = *self
            .structs
            .borrow_mut()
            .entry(key)
            .or_insert_with_key(|key| {
                // The key holds the supplied child pointers. Copy them into the context arena.
                unsafe {
                    alloc_copy_with(
                        |layout| Ok(self.arena.alloc_layout(layout)),
                        &key.1,
                        |fields| Type::Struct(StructType { is_packed, fields }),
                    )
                }
                .expect("cannot allocate type")
            });
        self.publish(node)
    }

    pub fn opaque_ty(&self, name: &str) -> Ty<'_> {
        let mut named = self.named.borrow_mut();
        if let Some(&node) = named.get(name) {
            return self.publish(node);
        }
        // The private index and type node use this name only while the arena is alive.
        let name = unsafe { &*(self.arena.alloc_str(name) as *const str) };
        let node = unsafe {
            alloc_copy_with(
                |layout| Ok(self.arena.alloc_layout(layout)),
                &[],
                |fields| {
                    Type::Named(NamedType {
                        is_opaque: true,
                        name,
                        is_packed: false,
                        fields,
                    })
                },
            )
        }
        .expect("cannot allocate type");
        named.insert(name, node);
        self.publish(node)
    }

    /// Create a distinct identified struct, including an identified empty body.
    pub fn named_struct_ty<'a>(
        &'a self,
        name: &str,
        children: &[Ty<'a>],
        is_packed: bool,
    ) -> Ty<'a> {
        let name = self.arena.alloc_str(name);
        let fields = children.iter().map(|ty| ty.0).collect::<Vec<_>>();
        // The arena owns the name and node; the returned lifetime covers each child.
        let node = unsafe {
            alloc_copy_with(
                |layout| Ok(self.arena.alloc_layout(layout)),
                &fields,
                |fields| {
                    Type::Named(NamedType {
                        name,
                        is_opaque: false,
                        is_packed,
                        fields,
                    })
                },
            )
        }
        .expect("cannot allocate identified struct");
        self.publish(node)
    }
    pub fn function_ty<'a>(&'a self, ret: Ty<'a>, args: &[Ty<'a>], vararg: bool) -> Ty<'a> {
        let key = (
            ret.0.cast(),
            vararg,
            args.iter().map(|ty| ty.0.cast()).collect(),
        );
        let node = *self
            .functions
            .borrow_mut()
            .entry(key)
            .or_insert_with_key(|key| {
                // The key holds the supplied child pointers. Copy them into the context arena.
                unsafe {
                    alloc_copy_with(
                        |layout| Ok(self.arena.alloc_layout(layout)),
                        &key.2,
                        |args| {
                            Type::Function(FunctionType {
                                ret: ret.0.cast(),
                                args,
                                vararg,
                            })
                        },
                    )
                }
                .expect("cannot allocate type")
            });
        self.publish(node)
    }

    pub fn symbol(&self, name: &str) -> crate::Symbol<'_> {
        let mut symbols = self.symbols.borrow_mut();
        let ptr = if let Some(&ptr) = symbols.get(name) {
            ptr
        } else {
            // Only this private index erases the arena lifetime. Returned handles
            // borrow self, and the arena never moves or resets while borrowed.
            let text = unsafe { &*(self.arena.alloc_str(name) as *const str) };
            let ptr = NonNull::from(self.arena.alloc(crate::symbol::SymbolNode(text)));
            symbols.insert(text, ptr);
            ptr
        };
        unsafe { crate::Symbol(ptr.as_ref()) }
    }

    pub fn create_module(&self, name: impl Into<Box<str>>) -> Module<'_> {
        Module::new(self, name.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn i128_is_a_128_bit_integer() {
        use pin_init::PtrPinWith;

        let ctx = Box::pin_with(Context::new()).unwrap();
        let ty = ctx.i128_ty();
        assert!(matches!(
            ty.as_type(),
            Type::Integer(IntegerType { bits: 128 })
        ));
        assert_eq!(ctx.integer_ty(128), ty);
    }

    #[test]
    fn struct_cache_retains_entry_after_field_context_drops() {
        use pin_init::PtrPinWith;

        let records = Box::pin_with(Context::new()).unwrap();
        {
            let fields = Box::pin_with(Context::new()).unwrap();
            records.struct_ty(&[fields.i32_ty()], false);
        }
        assert_eq!(records.structs.borrow().len(), 1);
    }

    #[test]
    fn array_elem_wraps_a_caller_supplied_node() {
        let node = Type::Void;
        let array = ArrayType {
            len: 1,
            elem: NonNull::from(&node),
        };
        // SAFETY: node remains alive and shared for the lifetime of the handle.
        let ty = unsafe { array.elem() };
        assert!(std::ptr::eq(ty.as_type(), &node));
    }

    #[test]
    fn handles_share_the_overlap_of_two_context_borrows() {
        fn pair<'a>(left: &'a Context, right: &'a Context) -> [Ty<'a>; 2] {
            [left.i32_ty(), right.i32_ty()]
        }

        use pin_init::PtrPinWith;
        let left = Box::pin_with(Context::new()).unwrap();
        {
            let right = Box::pin_with(Context::new()).unwrap();
            let [a, b] = pair(&left, &right);
            assert_eq!(a, left.i32_ty());
            assert_eq!(b, right.i32_ty());
            assert_ne!(a, b);
        }
        assert_eq!(left.i32_ty(), left.integer_ty(32));
    }
}
