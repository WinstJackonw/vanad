use core::slice;
use std::{
    alloc::{AllocError, Allocator, Layout},
    marker::{PhantomData, PhantomPinned},
    ptr::{self, NonNull},
};

use crate::traits::ListIndex;

pub struct Trailing<T: Copy, Index: ListIndex> {
    len: Index,
    _elem: PhantomData<T>,
    _pin: PhantomPinned,
}

impl<T: Copy, Index: ListIndex> Trailing<T, Index> {
    #[inline]
    pub fn len(&self) -> usize {
        self.len.to_usize()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn new(len: Index) -> Self {
        Self {
            len,
            _elem: PhantomData,
            _pin: PhantomPinned,
        }
    }
}

fn layout_for<H, T>(len: usize) -> (Layout, usize) {
    let tail = Layout::array::<T>(len).expect("trailing array too large");

    let (layout, offset) = Layout::new::<H>()
        .extend(tail)
        .expect("trailing allocation too large");

    (layout.pad_to_align(), offset)
}

pub unsafe fn alloc_copy<A: Allocator, H, T: Copy, Index: ListIndex>(
    allocator: A,
    elements: &[T],
    make_header: impl FnOnce(Trailing<T, Index>) -> H,
) -> Result<NonNull<H>, AllocError> {
    assert!(!std::mem::needs_drop::<H>());

    let (layout, offset) = layout_for::<H, T>(elements.len());

    let memory = allocator.allocate(layout)?.cast::<u8>();
    let header = memory.cast::<H>();

    unsafe {
        ptr::write(
            header.as_ptr(),
            make_header(Trailing::<T, Index>::new(Index::from_usize(elements.len()))),
        );
        let tail = memory.as_ptr().add(offset).cast::<T>();
        ptr::copy_nonoverlapping(elements.as_ptr(), tail, elements.len())
    }
    Ok(header)
}

pub unsafe fn slice_from<'a, H, T: Copy, Index: ListIndex>(
    base: NonNull<H>,
    marker: &'a Trailing<T, Index>,
) -> &'a [T] {
    let (_, offset) = layout_for::<H, T>(0);

    let data = unsafe { base.as_ptr().cast::<u8>().add(offset).cast::<T>() };

    unsafe { slice::from_raw_parts(data, marker.len.to_usize()) }
}
