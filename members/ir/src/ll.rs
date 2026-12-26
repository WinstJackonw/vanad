//! A subset of LLVM textual IR with opaque pointers, i1 through i128,
//! float, double and arrays. Supports scalar operations, calls, memory
//! access and control flow. PHI nodes map to block arguments.
//! This is not a full LLVM verifier. Names local to a function are
//! regenerated on output. Unsupported constructs return an error.
//! Source filenames and target directives are accepted but not retained.
use crate::*;
use std::collections::HashMap;
mod read;
mod write;
pub use read::parse;
pub use write::print;
#[cfg(test)]
mod tests;

type R<T> = Result<T, String>;

macro_rules! keywords {
    ($kind:ident, $parse:ident, $print:ident, $($variant:ident => $word:literal),*) => {
        fn $parse(s:&str)->Option<$kind>{match s { $($word=>Some($kind::$variant),)* _=>None }}
        fn $print(v:$kind)->&'static str { match v { $($kind::$variant=>$word,)* } }
    }
}
keywords!(
    BinOp, parse_binary, binary,
    Add => "add",
    Sub => "sub",
    Mul => "mul",
    UDiv => "udiv",
    SDiv => "sdiv",
    URem => "urem",
    SRem => "srem",
    Shl => "shl",
    LShr => "lshr",
    AShr => "ashr",
    And => "and",
    Or => "or",
    Xor => "xor",
    FAdd => "fadd",
    FSub => "fsub",
    FMul => "fmul",
    FDiv => "fdiv",
    FRem => "frem"
);

keywords!(
    CastOp, parse_cast, cast,
    Trunc => "trunc",
    ZExt => "zext",
    SExt => "sext",
    FPToUI => "fptoui",
    FPToSI => "fptosi",
    UIToFP => "uitofp",
    SIToFP => "sitofp",
    FPTrunc => "fptrunc",
    FPExt => "fpext",
    PtrToInt => "ptrtoint",
    IntToPtr => "inttoptr",
    Bitcast => "bitcast",
    AddrSpaceCast => "addrspacecast"
);

keywords!(
    IntPredicate, parse_icmp, icmp,
    Eq => "eq",
    Ne => "ne",
    Ult => "ult",
    Ule => "ule",
    Ugt => "ugt",
    Uge => "uge",
    Slt => "slt",
    Sle => "sle",
    Sgt => "sgt",
    Sge => "sge"
);

keywords!(
    FloatPredicate, parse_fcmp, fcmp,
    False => "false",
    Oeq => "oeq",
    Ogt => "ogt",
    Oge => "oge",
    Olt => "olt",
    Ole => "ole",
    One => "one",
    Ord => "ord",
    Uno => "uno",
    Ueq => "ueq",
    Ugt => "ugt",
    Uge => "uge",
    Ult => "ult",
    Ule => "ule",
    Une => "une",
    True => "true"
);

keywords!(
    GlobalLinkage, parse_linkage, linkage,
    External => "external",
    Appending => "appending",
    Internal => "internal",
    Private => "private",
    ExternalWeak => "extern_weak",
    Common => "common",
    AvailableExternally => "available_externally",
    Weak => "weak",
    WeakOdr => "weak_odr",
    LinkOnce => "linkonce",
    LinkOnceOdr => "linkonce_odr"
);

fn mask(bits: u32) -> u128 {
    u128::MAX >> (128 - bits)
}
fn number(bytes: &[u8]) -> R<u128> {
    let mut buf = [0; 16];
    if bytes.len() > 16 {
        return Err("integer exceeds 128 bits".into());
    }
    buf[..bytes.len()].copy_from_slice(bytes);
    Ok(u128::from_le_bytes(buf))
}
