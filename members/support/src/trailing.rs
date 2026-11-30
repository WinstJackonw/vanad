use core::slice;
use std::{
    alloc::{AllocError, Allocator, Layout},
    marker::{PhantomData, PhantomPinned},
    ptr::{self, NonNull},
};

use crate::traits::ListIndex;

#[derive(Debug)]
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

/// Allocates the header and its trailing elements together.
///
/// # Safety
/// The allocator must keep the allocation alive for all uses of the result.
/// If `H` reads its tail through a shared reference, `make_header` must put
/// the marker directly in `H`. Only allow those reads after this function
/// returns, and do not let safe code move or replace `H` or its marker.
/// The caller must drop the header before reclaiming the allocation if needed.
pub unsafe fn alloc_copy<A: Allocator, H, T: Copy, Index: ListIndex>(
    allocator: A,
    elements: &[T],
    make_header: impl FnOnce(Trailing<T, Index>) -> H,
) -> Result<NonNull<H>, AllocError> {
    unsafe {
        alloc_copy_with(
            |layout| allocator.allocate(layout).map(NonNull::cast),
            elements,
            make_header,
        )
    }
}

/// Allocates a trailing object using an exclusive allocator callback.
///
/// # Safety
/// The callback must provide fresh writable memory for the requested layout.
/// The lifetime and header requirements of [`alloc_copy`] also apply.
pub unsafe fn alloc_copy_with<H, T: Copy, Index: ListIndex>(
    allocate: impl FnOnce(Layout) -> Result<NonNull<u8>, AllocError>,
    elements: &[T],
    make_header: impl FnOnce(Trailing<T, Index>) -> H,
) -> Result<NonNull<H>, AllocError> {
    let len = Index::try_from_usize(elements.len()).ok_or(AllocError)?;
    let (layout, offset) = layout_for::<H, T>(elements.len());

    let memory = allocate(layout)?;
    let header = memory.cast::<H>();

    unsafe {
        ptr::write(header.as_ptr(), make_header(Trailing::<T, Index>::new(len)));
        let tail = memory.as_ptr().add(offset).cast::<T>();
        ptr::copy_nonoverlapping(elements.as_ptr(), tail, elements.len())
    }
    // A pointer derived from `&H` may only have provenance for the header.
    // Expose the allocation's provenance for later access to the tail by address.
    memory.expose_provenance();
    Ok(header)
}

/// # Safety
/// `base` must have provenance for the live allocation of the header and the
/// initialized trailing elements described by `marker`. Those elements must
/// remain immutable and valid for the lifetime of the returned slice.
pub unsafe fn slice_from<'a, H, T: Copy, Index: ListIndex>(
    base: NonNull<H>,
    marker: &'a Trailing<T, Index>,
) -> &'a [T] {
    let (_, offset) = layout_for::<H, T>(0);

    let data = unsafe { base.as_ptr().cast::<u8>().add(offset).cast::<T>() };

    unsafe { slice::from_raw_parts(data, marker.len.to_usize()) }
}
