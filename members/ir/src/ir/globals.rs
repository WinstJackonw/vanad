//! Linkage, visibility and storage shared by global definitions.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum GlobalLinkage {
    #[default]
    External = 0,
    Appending = 2,
    Internal = 3,
    Private = 9,
    ExternalWeak = 7,
    Common = 8,
    AvailableExternally = 12,
    Weak = 16,
    WeakOdr = 17,
    LinkOnce = 18,
    LinkOnceOdr = 19,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum UnnamedAddress {
    #[default]
    None = 0,
    Global = 1,
    Local = 2,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Visibility {
    #[default]
    Default = 0,
    Hidden = 1,
    Protected = 2,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ThreadLocalMode {
    #[default]
    None = 0,
    GeneralDynamic = 1,
    LocalDynamic = 2,
    InitialExec = 3,
    LocalExec = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComdatSelection {
    Any = 1,
    ExactMatch = 2,
    Largest = 3,
    NoDuplicates = 4,
    SameSize = 5,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Comdat<'a> {
    pub name: &'a [u8],
    pub selection: ComdatSelection,
}
