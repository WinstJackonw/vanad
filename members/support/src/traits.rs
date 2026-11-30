pub trait ListIndex: Copy + Eq + Ord {
    const MAX_LEN: usize;

    fn to_usize(self) -> usize;
    fn try_from_usize(value: usize) -> Option<Self>;
    fn from_usize(value: usize) -> Self;
}

macro_rules! impl_list_index{
    ($($ty: ty),* $(,)?) => {
        $(
            impl ListIndex for $ty{
    const MAX_LEN: usize = <$ty>::MAX as usize;

    #[inline]
    fn to_usize(self) -> usize{
        self as usize
    }

    #[inline]
    fn try_from_usize(value: usize) -> Option<Self>{
        <$ty>::try_from(value).ok()
    }

    #[inline]
    fn from_usize(value: usize) -> Self{
        debug_assert!(value <= Self::MAX_LEN, "index {} exceeds MAX {}", value, Self::MAX);
        value as $ty
    }

}
        )*
    }
}

// WARN: it's wrong for 32-bits but I dont care.
impl_list_index!(u8, u16, u32, u64, usize);
