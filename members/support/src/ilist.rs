use std::{
    alloc::{Allocator, Global},
    marker::PhantomData,
    ops::Deref,
    ptr::{self, NonNull},
};

use intrusive_collections::{
    Adapter, LinkedList, LinkedListLink, PointerOps, UnsafeRef, linked_list::LinkedListOps,
};

pub unsafe trait IlistAllocTraits<N> {
    type Owner: Deref<Target = N>;

    fn accepts(&self, owner: &Self::Owner) -> bool;
    fn into_raw(&self, owner: Self::Owner) -> NonNull<N>;

    unsafe fn from_raw(&self, node: NonNull<N>) -> Self::Owner;

    unsafe fn delete_node(&self, node: NonNull<N>) {
        drop(unsafe { self.from_raw(node) });
    }

    fn compatible(&self, source: &Self) -> bool;
}
pub struct BoxAlloc<'a, A: Allocator = Global> {
    allocator: &'a A,
}

impl<'a, A: Allocator> BoxAlloc<'a, A> {
    pub fn new(allocator: &'a A) -> Self {
        Self { allocator }
    }

    pub fn allocate_node<N>(&self, value: N) -> Box<N, &'a A> {
        Box::new_in(value, self.allocator)
    }
}

unsafe impl<'a, N, A: Allocator> IlistAllocTraits<N> for BoxAlloc<'a, A> {
    type Owner = Box<N, &'a A>;

    fn accepts(&self, owner: &Self::Owner) -> bool {
        ptr::eq(*Box::allocator(owner), self.allocator)
    }

    fn into_raw(&self, owner: Self::Owner) -> NonNull<N> {
        assert!(self.accepts(&owner));

        let (ptr, _) = Box::into_raw_with_allocator(owner);

        NonNull::new(ptr).unwrap()
    }

    unsafe fn from_raw(&self, node: NonNull<N>) -> Self::Owner {
        unsafe { Box::from_raw_in(node.as_ptr(), self.allocator) }
    }

    fn compatible(&self, source: &Self) -> bool {
        ptr::eq(self.allocator, source.allocator)
    }
}

static GLOBAL: Global = Global;

impl Default for BoxAlloc<'static, Global> {
    fn default() -> Self {
        Self::new(&GLOBAL)
    }
}

pub struct NoAlloc<'a, N> {
    marker: PhantomData<&'a N>,
}

impl<'a, N> Default for NoAlloc<'a, N> {
    fn default() -> Self {
        Self {
            marker: PhantomData,
        }
    }
}

unsafe impl<'a, N: 'a> IlistAllocTraits<N> for NoAlloc<'a, N> {
    type Owner = &'a N;

    fn accepts(&self, _: &Self::Owner) -> bool {
        true
    }

    fn into_raw(&self, node: Self::Owner) -> NonNull<N> {
        NonNull::from(node)
    }

    unsafe fn from_raw(&self, node: NonNull<N>) -> Self::Owner {
        unsafe { node.as_ref() }
    }

    unsafe fn delete_node(&self, _: NonNull<N>) {}

    fn compatible(&self, _: &Self) -> bool {
        true
    }
}

pub unsafe trait IntrusiveList {
    type Node;

    fn is_empty(&self) -> bool;

    fn can_insert(&self, node: &Self::Node) -> bool;

    fn iter(&self) -> impl Iterator<Item = &Self::Node> + '_;

    fn front(&self) -> Option<&Self::Node>;

    fn back(&self) -> Option<&Self::Node>;

    unsafe fn prev(&self, node: NonNull<Self::Node>) -> Option<&Self::Node>;
    unsafe fn next(&self, node: NonNull<Self::Node>) -> Option<&Self::Node>;
    unsafe fn push_front_raw(&mut self, node: NonNull<Self::Node>);
    unsafe fn push_back_raw(&mut self, node: NonNull<Self::Node>);
    unsafe fn insert_before_raw(
        &mut self,
        position: NonNull<Self::Node>,
        node: NonNull<Self::Node>,
    );
    unsafe fn insert_after_raw(&mut self, position: NonNull<Self::Node>, node: NonNull<Self::Node>);
    unsafe fn remove_raw(&mut self, node: NonNull<Self::Node>) -> NonNull<Self::Node>;
    fn pop_front_raw(&mut self) -> Option<NonNull<Self::Node>>;
    fn pop_back_raw(&mut self) -> Option<NonNull<Self::Node>>;
    fn find(&self, node: NonNull<Self::Node>) -> Option<&Self::Node> {
        self.iter().find(|n| NonNull::from(*n) == node)
    }
}

pub struct SimpleIlist<A>
where
    A: Adapter,
    A::LinkOps: LinkedListOps,
{
    inner: LinkedList<A>,
    adapter: A,
}

impl<A> SimpleIlist<A>
where
    A: Adapter + Copy,
    A::LinkOps: LinkedListOps,
{
    pub fn new(adapter: A) -> Self {
        Self {
            inner: LinkedList::new(adapter),
            adapter,
        }
    }
}

unsafe impl<A, N> IntrusiveList for SimpleIlist<A>
where
    A: Adapter + Copy,
    A::LinkOps: LinkedListOps<LinkPtr = NonNull<LinkedListLink>>,
    A::PointerOps: PointerOps<Value = N, Pointer = UnsafeRef<N>>,
{
    type Node = N;

    fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    fn can_insert(&self, node: &Self::Node) -> bool {
        unsafe { !self.adapter.get_link(node).as_ref().is_linked() }
    }

    fn iter(&self) -> impl Iterator<Item = &Self::Node> + '_ {
        self.inner.iter()
    }

    fn front(&self) -> Option<&N> {
        self.inner.front().get()
    }
    fn back(&self) -> Option<&N> {
        self.inner.back().get()
    }

    unsafe fn next(&self, node: NonNull<N>) -> Option<&N> {
        let mut cursor = unsafe { self.inner.cursor_from_ptr(node.as_ptr()) };

        cursor.move_next();
        cursor.get()
    }

    unsafe fn prev(&self, node: NonNull<N>) -> Option<&N> {
        let mut cursor = unsafe { self.inner.cursor_from_ptr(node.as_ptr()) };

        cursor.move_prev();
        cursor.get()
    }
    unsafe fn push_back_raw(&mut self, node: NonNull<Self::Node>) {
        self.inner
            .push_back(unsafe { UnsafeRef::from_raw(node.as_ptr()) })
    }

    unsafe fn insert_before_raw(&mut self, position: NonNull<N>, node: NonNull<N>) {
        let mut cursor = unsafe { self.inner.cursor_mut_from_ptr(position.as_ptr()) };

        cursor.insert_before(unsafe { UnsafeRef::from_raw(node.as_ptr()) });
    }

    unsafe fn insert_after_raw(&mut self, position: NonNull<N>, node: NonNull<N>) {
        let mut cursor = unsafe { self.inner.cursor_mut_from_ptr(position.as_ptr()) };

        cursor.insert_after(unsafe { UnsafeRef::from_raw(node.as_ptr()) });
    }

    unsafe fn remove_raw(&mut self, node: NonNull<Self::Node>) -> NonNull<Self::Node> {
        let mut cursor = unsafe { self.inner.cursor_mut_from_ptr(node.as_ptr()) };

        let removed = cursor.remove().unwrap();

        NonNull::new(UnsafeRef::into_raw(removed)).unwrap()
    }

    fn pop_front_raw(&mut self) -> Option<NonNull<Self::Node>> {
        NonNull::new(UnsafeRef::into_raw(self.inner.pop_front()?))
    }

    unsafe fn push_front_raw(&mut self, node: NonNull<Self::Node>) {
        self.inner
            .push_front(unsafe { UnsafeRef::from_raw(node.as_ptr()) })
    }

    fn pop_back_raw(&mut self) -> Option<NonNull<Self::Node>> {
        NonNull::new(UnsafeRef::into_raw(self.inner.pop_back()?))
    }
}
pub struct Node<T> {
    link: LinkedListLink,
    value: T,
}

impl<T> Node<T> {
    pub fn value(&self) -> &T {
        &self.value
    }
}

pub trait IlistCallbackTraits<N>: Sized {
    type Data;
    type Error;

    fn data(&self, node: NonNull<N>) -> &Self::Data;

    fn validate_insert(&self, _data: &Self::Data) -> Result<(), Self::Error> {
        Ok(())
    }

    fn add_node_to_list(&mut self, node: NonNull<N>, data: Self::Data);

    fn remove_node_from_list(&mut self, node: NonNull<N>) -> Self::Data;

    fn transfer_nodes_from_list(&mut self, source: &mut Self, node: NonNull<N>) {
        let data = source.remove_node_from_list(node);

        self.add_node_to_list(node, data);
    }
}

use std::convert::Infallible;

#[derive(Default)]
pub struct NoCallbacks;

impl<N> IlistCallbackTraits<N> for NoCallbacks {
    type Data = ();
    type Error = Infallible;

    fn data(&self, _: NonNull<N>) -> &() {
        &()
    }

    fn add_node_to_list(&mut self, _: NonNull<N>, _: ()) {}

    fn remove_node_from_list(&mut self, _: NonNull<N>) {}
}

pub trait IlistTraits<N> {
    type Owner: Deref<Target = N>;
    type Data;
    type Error;

    type Alloc: IlistAllocTraits<N, Owner = Self::Owner>;

    type Callbacks: IlistCallbackTraits<N, Data = Self::Data, Error = Self::Error>;

    fn alloc(&self) -> &Self::Alloc;

    fn callbacks(&self) -> &Self::Callbacks;

    fn callbacks_mut(&mut self) -> &mut Self::Callbacks;
}

pub struct Traits<A, C> {
    alloc: A,
    callbacks: C,
}

impl<A, C> Traits<A, C> {
    pub fn new(alloc: A, callbacks: C) -> Self {
        Self { alloc, callbacks }
    }
}

impl<N, A, C> IlistTraits<N> for Traits<A, C>
where
    A: IlistAllocTraits<N>,
    C: IlistCallbackTraits<N>,
{
    type Owner = A::Owner;
    type Data = C::Data;
    type Error = C::Error;

    type Alloc = A;
    type Callbacks = C;

    fn alloc(&self) -> &A {
        &self.alloc
    }

    fn callbacks(&self) -> &C {
        &self.callbacks
    }

    fn callbacks_mut(&mut self) -> &mut C {
        &mut self.callbacks
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum ListError<E> {
    AllocatorMismatch,
    AlreadyLinked,
    NotMember,
    Callback(E),
}

pub struct Iplist<L, T>
where
    L: IntrusiveList,
    T: IlistTraits<L::Node>,
{
    list: L,
    traits: T,
}

impl<L, T> Iplist<L, T>
where
    L: IntrusiveList,
    T: IlistTraits<L::Node>,
{
    pub fn new(list: L, traits: T) -> Self {
        assert!(list.is_empty());

        Self { list, traits }
    }

    pub fn iter(&self) -> impl Iterator<Item = &L::Node> + '_ {
        self.list.iter()
    }

    pub fn push_back(
        &mut self,
        owner: T::Owner,
        data: T::Data,
    ) -> Result<NonNull<L::Node>, ListError<T::Error>> {
        if !self.traits.alloc().accepts(&owner) {
            return Err(ListError::AllocatorMismatch);
        }

        if !self.list.can_insert(&owner) {
            return Err(ListError::AlreadyLinked);
        }

        self.traits
            .callbacks()
            .validate_insert(&data)
            .map_err(ListError::Callback)?;

        let node = self.traits.alloc().into_raw(owner);

        unsafe {
            self.list.push_back_raw(node);
        }

        self.traits.callbacks_mut().add_node_to_list(node, data);

        Ok(node)
    }

    pub unsafe fn remove(
        &mut self,
        node: NonNull<L::Node>,
    ) -> Result<(T::Owner, T::Data), ListError<T::Error>> {
        unsafe {
            let node = self.list.remove_raw(node);
        }

        let owner = unsafe { self.traits.alloc().from_raw(node) };

        let data = self.traits.callbacks_mut().remove_node_from_list(node);

        Ok((owner, data))
    }

    pub unsafe fn erase(&mut self, node: NonNull<L::Node>) -> Result<(), ListError<T::Error>> {
        unsafe {
            let node = self.list.remove_raw(node);
        }

        self.traits.callbacks_mut().remove_node_from_list(node);

        unsafe {
            self.traits.alloc().delete_node(node);
        }

        Ok(())
    }

    pub fn clear(&mut self) {
        while let Some(node) = self.list.pop_front_raw() {
            self.traits.callbacks_mut().remove_node_from_list(node);

            unsafe {
                self.traits.alloc().delete_node(node);
            }
        }
    }
}

impl<L, T> Drop for Iplist<L, T>
where
    L: IntrusiveList,
    T: IlistTraits<L::Node>,
{
    fn drop(&mut self) {
        self.clear();
    }
}

impl<L, T> Iplist<L, T>
where
    L: IntrusiveList,
    T: IlistTraits<L::Node>,
{
    pub fn splice_back(
        &mut self,
        source: &mut Self,
        node: NonNull<L::Node>,
    ) -> Result<(), ListError<T::Error>> {
        if !self.traits.alloc().compatible(source.traits.alloc()) {
            return Err(ListError::AllocatorMismatch);
        }

        if source.list.find(node).is_none() {
            return Err(ListError::NotMember);
        }

        self.traits
            .callbacks()
            .validate_insert(source.traits.callbacks().data(node))
            .map_err(ListError::Callback)?;

        // TODO: Check safety
        unsafe {
            let node = source.list.remove_raw(node);

            self.list.push_back_raw(node);
        }

        self.traits
            .callbacks_mut()
            .transfer_nodes_from_list(source.traits.callbacks_mut(), node);

        Ok(())
    }
}
