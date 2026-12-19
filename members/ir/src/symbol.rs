use std::{fmt, ops::Deref};

#[derive(Debug)]
pub(crate) struct SymbolNode<'a>(pub &'a str);

/// Interned spelling. Identity is local to a Context, bindings are local to a Module.
#[repr(transparent)]
#[derive(Clone, Copy, Debug)]
pub struct Symbol<'a>(pub(crate) &'a SymbolNode<'a>);
impl<'a> Symbol<'a> {
    pub fn as_str(self) -> &'a str {
        self.0.0
    }
}
impl Deref for Symbol<'_> {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}
impl fmt::Display for Symbol<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self)
    }
}
impl PartialEq for Symbol<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}
impl Eq for Symbol<'_> {}
impl std::hash::Hash for Symbol<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::ptr::hash(self.0, state)
    }
}
impl PartialEq<&str> for Symbol<'_> {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}
