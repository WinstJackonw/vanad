pub trait ListIndex: Copy + Eq + Ord {
    const MAX: usize;

    fn to_usize(self) -> usize;
    fn try_from_usize(value: usize) -> Option<Self>;
    unsafe fn from_usize(value: usize) -> Self;
}
