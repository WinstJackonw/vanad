use super::*;
use std::fmt::Write;

fn ty(t: Ty) -> R<String> {
    Ok(match t.as_type() {
        Type::Void => "void".into(),
        Type::Float => "float".into(),
        Type::Double => "double".into(),
        Type::Pointer(p) if p.addr_space() == 0 => "ptr".into(),
        Type::Integer(i) if i.bits() <= 128 => format!("i{}", i.bits()),
        // The array node and element are owned by the same context.
        Type::Array(a) => format!("[{} x {}]", a.len(), ty(unsafe { a.elem() })?),
        _ => return Err(format!("unsupported type {t:?}")),
    })
}
fn global(s: Symbol) -> R<String> {
    if s.is_empty()
        || s.starts_with(|c: char| c.is_ascii_digit())
        || !s
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "-._$".contains(c))
    {
        return Err(format!("unsupported global name {s}"));
    }
    Ok(format!("@{s}"))
}
fn constant(t: Ty, k: Constant) -> R<String> {
    use Constant::*;
    Ok(match k {
        Integer(bytes) => number(bytes)?.to_string(),
        Float(bits) => format!("0x{:016X}", (f32::from_bits(bits) as f64).to_bits()),
        Double(bits) => format!("0x{bits:016X}"),
        Undef => "undef".into(),
        Poison => "poison".into(),
        NullPointer => "null".into(),
        AggregateZero => "zeroinitializer".into(),
        GlobalAddress(s) => global(s)?,
        ByteArray(bytes) => {
            let Type::Array(a) = t.as_type() else {
                return Err("expected byte array".into());
            };
            // The element is interned in the same context as its array.
            if !matches!(unsafe{a.elem()}.as_type(),Type::Integer(i) if i.bits()==8) {
                return Err("expected i8 elements".into());
            }
            let mut s = String::from("c\"");
            for &b in bytes {
                if (32..=126).contains(&b) && !matches!(b, b'"' | b'\\') {
                    s.push(b as char)
                } else {
                    write!(s, "\\{b:02X}").unwrap()
                }
            }
            s.push('"');
            s
        }
        Aggregate(parts) => {
            let Type::Array(a) = t.as_type() else {
                return Err("unsupported aggregate".into());
            };
            // The type has been interned in the module context.
            let elem = unsafe { a.elem() };
            let name = ty(elem)?;
            let mut items = vec![];
            for &part in parts {
                items.push(format!("{name} {}", constant(elem, part)?))
            }
            format!("[{}]", items.join(", "))
        }
        _ => return Err("unsupported constant".into()),
    })
}
fn align(n: u32) -> String {
    if n == 0 {
        String::new()
    } else {
        format!(", align {n}")
    }
}
fn prefix(l: GlobalLinkage) -> String {
    if l == GlobalLinkage::External {
        String::new()
    } else {
        format!("{} ", linkage(l))
    }
}
fn signature(args: Vec<String>, var: bool) -> String {
    let mut args = args;
    if var {
        args.push("...".into())
    }
    format!("({})", args.join(", "))
}
fn header(name: Symbol, sig: Ty, a: &FunctionAttributes, def: bool) -> R<String> {
    let Type::Function(ft) = sig.as_type() else {
        return Err("expected function type".into());
    };
    let mut rest = a.clone();
    rest.linkage = GlobalLinkage::External;
    rest.properties.no_inline = false;
    if rest.parameter_attributes.iter().all(Vec::is_empty) {
        rest.parameter_attributes.clear()
    }
    if rest != FunctionAttributes::default() {
        return Err(format!("unsupported attributes on {name}"));
    }
    let mut args = vec![];
    for (i, &t) in sig.as_type().tail().iter().enumerate() {
        let mut text = ty(t)?;
        if def {
            write!(text, " %v{i}").unwrap()
        }
        args.push(text)
    }
    Ok(format!(
        "{}{} {}{}{}",
        prefix(a.linkage),
        ty(ft.ret())?,
        global(name)?,
        signature(args, ft.vararg()),
        if a.properties.no_inline {
            " noinline"
        } else {
            ""
        }
    ))
}

/// Render a verified module as LLVM assembly.
pub fn print(m: &Module) -> R<String> {
    m.verify()?;
    let mut out = String::new();
    let mut globals: Vec<_> = m.globals().collect();
    globals.sort_unstable_by_key(|g| g.symbol.as_str());
    for g in globals {
        let a = g.attributes;
        if g.address_space != 0
            || g.thread_local != ThreadLocalMode::None
            || a != (GlobalAttributes {
                linkage: a.linkage,
                alignment: a.alignment,
                unnamed_address: a.unnamed_address,
                ..Default::default()
            })
        {
            return Err(format!("unsupported attributes on {}", g.symbol));
        }
        let link = if g.initializer.is_none() && a.linkage == GlobalLinkage::External {
            "external ".into()
        } else {
            prefix(a.linkage)
        };
        write!(
            out,
            "{} = {link}{}{} {}",
            global(g.symbol)?,
            match a.unnamed_address {
                UnnamedAddress::None => "",
                UnnamedAddress::Global => "unnamed_addr ",
                UnnamedAddress::Local => "local_unnamed_addr ",
            },
            if g.constant { "constant" } else { "global" },
            ty(g.element_type)?
        )
        .unwrap();
        if let Some(k) = g.initializer {
            write!(out, " {}", constant(g.element_type, k)?).unwrap()
        }
        writeln!(out, "{}", align(a.alignment)).unwrap()
    }
    let mut declarations: Vec<_> = m.declarations().collect();
    declarations.sort_unstable_by_key(|d| d.symbol.as_str());
    for d in declarations {
        writeln!(
            out,
            "declare {}",
            header(d.symbol, d.signature, &d.attributes, false)?
        )
        .unwrap()
    }
    for f in m.functions() {
        writeln!(
            out,
            "define {} {{",
            header(f.symbol(), f.signature(), f.attributes(), true)?
        )
        .unwrap();
        body(f, &mut out)?;
        out.push_str("}\n")
    }
    Ok(out)
}
type Names<'c> = HashMap<Value<'c>, String>;
fn value<'c>(names: &Names<'c>, v: Value<'c>) -> R<String> {
    names
        .get(&v)
        .cloned()
        .ok_or_else(|| "value outside function".into())
}
fn typed<'c>(names: &Names<'c>, v: Value<'c>) -> R<String> {
    Ok(format!("{} {}", ty(v.ty())?, value(names, v)?))
}
fn body<'c>(f: &Function<'c>, out: &mut String) -> R<()> {
    let mut names = HashMap::new();
    let mut labels = HashMap::new();
    let mut incoming = HashMap::new();
    let mut next = 0;
    for (i, &b) in f.blocks().iter().enumerate() {
        labels.insert(b, format!("bb{i}"));
        for a in b.arguments() {
            names.insert(a.value(), format!("%v{next}"));
            next += 1
        }
        for op in b.operations() {
            let v = op.result().value();
            if let OpKind::Constant(k) = op.kind() {
                names.insert(v, constant(v.ty(), *k)?);
            } else if !matches!(v.ty().as_type(), Type::Void) {
                names.insert(v, format!("%v{next}"));
                next += 1
            }
        }
        for &edge in b.terminator().successor_edges() {
            incoming
                .entry(edge.destination)
                .or_insert_with(Vec::new)
                .push((b, edge.arguments))
        }
    }
    let dest = |e: Edge<'c, Operand<'c>>| format!("label %{}", labels[&e.destination]);
    for &b in f.blocks() {
        writeln!(out, "{}:", labels[&b]).unwrap();
        if b != f.entry() {
            for (i, arg) in b.arguments().enumerate() {
                let mut pairs = vec![];
                let mut seen = HashMap::new();
                for &(pred, args) in incoming.get(&b).ok_or("phi without predecessors")? {
                    let input = value(&names, args[i].value())?;
                    if seen
                        .insert(pred, input.clone())
                        .is_some_and(|old| old != input)
                    {
                        return Err("different phi inputs on parallel edges".into());
                    }
                    pairs.push(format!("[ {input}, %{} ]", labels[&pred]))
                }
                writeln!(
                    out,
                    "  {} = phi {} {}",
                    names[&arg.value()],
                    ty(arg.ty())?,
                    pairs.join(", ")
                )
                .unwrap()
            }
        }
        for op in b.operations() {
            if matches!(op.kind(), OpKind::Constant(_)) {
                continue;
            }
            out.push_str("  ");
            if let Some(name) = names.get(&op.result().value()) {
                write!(out, "{name} = ").unwrap()
            }
            writeln!(out, "{}", instruction(&names, op)?).unwrap()
        }
        use Terminator::*;
        let text = match b.terminator() {
            Return(None) => "ret void".into(),
            Return(Some(v)) => format!("ret {}", typed(&names, v.value())?),
            Unreachable => "unreachable".into(),
            Branch(e) => format!("br {}", dest(e)),
            Conditional { condition, yes, no } => format!(
                "br {}, {}, {}",
                typed(&names, condition.value())?,
                dest(yes),
                dest(no)
            ),
            Switch {
                value: v,
                default,
                cases,
            } => {
                let mut s = format!("switch {}, {} [", typed(&names, v.value())?, dest(default));
                for &(key, e) in cases {
                    write!(s, "\n    {} {key}, {}", ty(v.value().ty())?, dest(e)).unwrap()
                }
                s.push_str("\n  ]");
                s
            }
        };
        writeln!(out, "  {text}").unwrap()
    }
    Ok(())
}
fn instruction<'c>(names: &Names<'c>, op: Op<'c>) -> R<String> {
    use OpKind::*;
    let args: Vec<_> = op.operands().map(|o| o.value()).collect();
    let arg = |i: usize| typed(names, args[i]);
    let bare = |i: usize| value(names, args[i]);
    let result = ty(op.result().value().ty())?;
    let flags = op.flags();
    let vol = |v| if v { "volatile " } else { "" };
    if flags != 0 && !matches!(op.kind(), Binary(_) | GetElementPtr(_) | Call(_)) {
        return Err("unsupported instruction flags".into());
    }
    Ok(match op.kind() {
        Binary(k) => {
            let modifier = match (k, flags) {
                (_, 0) => "",
                (BinOp::SDiv | BinOp::UDiv | BinOp::LShr | BinOp::AShr, 1) => " exact",
                (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl, 1..=3) => {
                    ["", " nuw", " nsw", " nuw nsw"][flags as usize]
                }
                _ => return Err("unsupported binary flags".into()),
            };
            format!("{}{modifier} {}, {}", binary(k), arg(0)?, bare(1)?)
        }
        Cast(k) => format!("{} {} to {result}", cast(k), arg(0)?),
        ICmp(p) => format!("icmp {} {}, {}", icmp(p), arg(0)?, bare(1)?),
        FCmp(p) => format!("fcmp {} {}, {}", fcmp(p), arg(0)?, bare(1)?),
        Freeze => format!("freeze {}", arg(0)?),
        FNeg => format!("fneg {}", arg(0)?),
        Select => format!("select {}, {}, {}", arg(0)?, arg(1)?, arg(2)?),
        Alloca { element, align: n } => format!("alloca {}, {}{}", ty(element)?, arg(0)?, align(n)),
        Load { align: n, volatile } => {
            format!("load {}{result}, {}{}", vol(volatile), arg(0)?, align(n))
        }
        Store { align: n, volatile } => format!(
            "store {}{}, {}{}",
            vol(volatile),
            arg(1)?,
            arg(0)?,
            align(n)
        ),
        GetElementPtr(t) if flags <= 1 => format!(
            "getelementptr {}{}, {}",
            if flags == 1 { "inbounds " } else { "" },
            ty(t)?,
            (0..args.len()).map(arg).collect::<R<Vec<_>>>()?.join(", ")
        ),
        Call(callee) => {
            if op.calling_convention() != CallingConvention::C
                || op.no_inline()
                || op.call_fast_math() != 0
                || op.return_extension().is_some()
                || !op.argument_extensions().is_empty()
            {
                return Err("unsupported call attributes".into());
            }
            let tail = match op.tail_call_kind() {
                TailCallKind::None => "",
                TailCallKind::Tail => "tail ",
                TailCallKind::MustTail => "musttail ",
                TailCallKind::NoTail => "notail ",
            };
            let (name, start) = match callee {
                Callee::Direct(s) => (global(s)?, 0),
                Callee::Indirect => (bare(0)?, 1),
            };
            let mut sig = String::new();
            if let Some(n) = op.variadic_fixed_count() {
                sig.push(' ');
                sig.push_str(&signature(
                    args[start..start + n]
                        .iter()
                        .map(|v| ty(v.ty()))
                        .collect::<R<_>>()?,
                    true,
                ))
            }
            format!(
                "{tail}call {result}{sig} {name}{}",
                signature((start..args.len()).map(arg).collect::<R<_>>()?, false)
            )
        }
        k => return Err(format!("unsupported instruction {k:?}")),
    })
}
