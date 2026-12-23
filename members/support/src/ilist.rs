use std::{
    alloc::{Allocator, Global},
    marker::PhantomData,
    ops::Deref,
    ptr::{self, NonNull},
};

use intrusive_collections::{
    Adapter, LinkedList, LinkedListLink, PointerOps, UnsafeRef, intrusive_adapter,
    linked_list::LinkedListOps,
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
    value: std::cell::UnsafeCell<T>,
}

impl<T> Node<T> {
    pub fn new(value: T) -> Self {
        Self {
            link: LinkedListLink::new(),
            value: std::cell::UnsafeCell::new(value),
        }
    }
    pub fn value_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }
    pub fn value(&self) -> &T {
        unsafe { &*self.value.get() }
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

    pub unsafe fn remove(&mut self, node: NonNull<L::Node>) -> (T::Owner, T::Data) {
        let node = unsafe { self.list.remove_raw(node) };

        let data = self.traits.callbacks_mut().remove_node_from_list(node);

        let owner = unsafe { self.traits.alloc().from_raw(node) };

        (owner, data)
    }

    pub unsafe fn erase(&mut self, node: NonNull<L::Node>) {
        let node = unsafe { self.list.remove_raw(node) };

        self.traits.callbacks_mut().remove_node_from_list(node);

        unsafe {
            self.traits.alloc().delete_node(node);
        }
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

intrusive_adapter!(pub NodeAdapter<T> = UnsafeRef<Node<T>>: Node<T> { link => LinkedListLink });
intrusive_adapter!(OwnedAdapter<T> = Box<Node<T>>: Node<T> { link => LinkedListLink });

/// Owns each linked node in a separate allocation. Moving the list or
/// appending another node leaves existing nodes at their original addresses.
pub struct OwnedIlist<T> {
    inner: LinkedList<OwnedAdapter<T>>,
    len: usize,
}

impl<T> OwnedIlist<T> {
    pub fn new() -> Self {
        Self {
            inner: LinkedList::new(OwnedAdapter::new()),
            len: 0,
        }
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }
    pub fn push_back(&mut self, value: T) {
        self.inner.push_back(Box::new(Node::new(value)));
        self.len += 1;
    }
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        let mut cursor = self.inner.front_mut();
        while let Some(node) = cursor.get() {
            if keep(node.value()) {
                cursor.move_next();
            } else {
                self.len -= 1;
                // Removing the current node advances the cursor to its successor.
                drop(cursor.remove().unwrap());
            }
        }
    }
    pub fn front(&self) -> Option<&T> {
        self.inner.front().get().map(Node::value)
    }
    pub fn back_node(&self) -> Option<&Node<T>> {
        self.inner.back().get()
    }
    pub fn back(&self) -> Option<&T> {
        self.back_node().map(Node::value)
    }
    pub fn front_mut(&mut self) -> Option<&mut T> {
        self.iter_mut().next()
    }
    pub fn back_mut(&mut self) -> Option<&mut T> {
        self.iter_mut().next_back()
    }
    pub fn nodes(&self) -> impl DoubleEndedIterator<Item = &Node<T>> {
        self.inner.iter()
    }
    pub fn iter(&self) -> OwnedIter<'_, T> {
        OwnedIter {
            inner: self.inner.iter(),
            remaining: self.len,
        }
    }
    pub fn iter_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut T> {
        // The exclusive list borrow prevents other access to the payloads.
        // Each node is yielded once, including when mixing next and next_back.
        // Only the disjoint UnsafeCell payload is mutated, never its links.
        self.inner
            .iter()
            .map(|node| unsafe { &mut *node.value.get() })
    }
}

pub struct OwnedIter<'a, T> {
    inner: intrusive_collections::linked_list::Iter<'a, OwnedAdapter<T>>,
    remaining: usize,
}
impl<'a, T> Iterator for OwnedIter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<Self::Item> {
        let node = self.inner.next()?;
        self.remaining -= 1;
        Some(node.value())
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}
impl<T> DoubleEndedIterator for OwnedIter<'_, T> {
    fn next_back(&mut self) -> Option<Self::Item> {
        let node = self.inner.next_back()?;
        self.remaining -= 1;
        Some(node.value())
    }
}
impl<T> ExactSizeIterator for OwnedIter<'_, T> {}
impl<'a, T> IntoIterator for &'a OwnedIlist<T> {
    type Item = &'a T;
    type IntoIter = OwnedIter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<T> Default for OwnedIlist<T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<T> Extend<T> for OwnedIlist<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        for value in iter {
            self.push_back(value);
        }
    }
}
impl<T> FromIterator<T> for OwnedIlist<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut list = Self::new();
        list.extend(iter);
        list
    }
}
impl<T: Clone> Clone for OwnedIlist<T> {
    fn clone(&self) -> Self {
        self.iter().cloned().collect()
    }
}

#[cfg(test)]
mod owned_tests {
    use super::OwnedIlist;
    use std::rc::Rc;

    #[test]
    fn retain_unlinks_and_drops_only_removed_nodes() {
        let token = Rc::new(());
        let mut list: OwnedIlist<_> = (0..5).map(|i| (i, token.clone())).collect();
        let survivor = std::ptr::from_ref(list.iter().nth(1).unwrap());
        list.retain(|(i, _)| i % 2 == 1);
        assert_eq!(list.len(), 2);
        assert_eq!(Rc::strong_count(&token), 3);
        assert_eq!(survivor, std::ptr::from_ref(list.front().unwrap()));
        assert_eq!(list.back().unwrap().0, 3);
        list.retain(|_| false);
        assert!(list.is_empty());
        assert_eq!(list.len(), 0);
        assert_eq!(Rc::strong_count(&token), 1);
        list.push_back((5, token.clone()));
        drop(list);
        assert_eq!(Rc::strong_count(&token), 1);
    }

    #[test]
    fn mutable_iteration_visits_each_payload_once() {
        let mut list: OwnedIlist<_> = (0..3).collect();
        let original = list.clone();
        let mut iter = list.iter_mut();
        let first = iter.next().unwrap();
        let last = iter.next_back().unwrap();
        let middle = iter.next().unwrap();
        assert!(iter.next_back().is_none());
        (*first, *middle, *last) = (3, 4, 5);
        drop(iter);
        assert!(list.iter().rev().copied().eq([5, 4, 3]));
        assert!(original.iter().copied().eq(0..3));
    }
}
