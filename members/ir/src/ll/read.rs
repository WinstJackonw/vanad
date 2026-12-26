use super::*;

/// Parse an LLVM assembly module into the supplied context.
pub fn parse<'c>(ctx: &'c Context, source: &str) -> R<Module<'c>> {
    let mut tokens = vec![];
    for (line, mut s) in source.lines().enumerate() {
        loop {
            s = s.trim_start();
            if s.is_empty() || s.starts_with(';') {
                break;
            }
            let n = if let Some(rest) = s.strip_prefix('"') {
                rest.find('"')
                    .ok_or_else(|| format!("line {}: unterminated string", line + 1))?
                    + 2
            } else {
                match s.find(|c: char| c.is_whitespace() || "=,(){}[]:;\"".contains(c)) {
                    Some(0) => 1,
                    Some(n) => n,
                    None => s.len(),
                }
            };
            tokens.push((line + 1, &s[..n]));
            s = &s[n..];
        }
    }
    let mut p = Reader {
        ctx,
        tokens,
        pos: 0,
        values: HashMap::new(),
        forward: HashMap::new(),
    };
    p.module().map_err(|e| {
        format!(
            "line {}: {e}",
            p.tokens.get(p.pos.saturating_sub(1)).map_or(1, |x| x.0)
        )
    })
}
struct Reader<'c, 's> {
    ctx: &'c Context,
    tokens: Vec<(usize, &'s str)>,
    pos: usize,
    values: HashMap<&'s str, Value<'c>>,
    forward: HashMap<&'s str, Op<'c>>,
}
fn local(s: &str) -> R<&str> {
    s.strip_prefix('%')
        .filter(|x| !x.is_empty())
        .ok_or_else(|| format!("expected local name, got {s}"))
}
fn pointer(v: Value) -> R<Value> {
    if matches!(v.ty().as_type(), Type::Pointer(_)) {
        Ok(v)
    } else {
        Err("expected pointer".into())
    }
}
impl<'c: 's, 's> Reader<'c, 's> {
    fn peek(&self) -> &'s str {
        self.tokens.get(self.pos).map_or("", |t| t.1)
    }
    fn take(&mut self) -> R<&'s str> {
        let s = self.peek();
        if s.is_empty() {
            return Err("unexpected end of input".into());
        }
        self.pos += 1;
        Ok(s)
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.peek() != s {
            return false;
        }
        self.pos += 1;
        true
    }
    fn need(&mut self, s: &str) -> R<()> {
        let t = self.take()?;
        if t == s {
            Ok(())
        } else {
            Err(format!("expected {s}, got {t}"))
        }
    }
    fn global(&mut self) -> R<&'s str> {
        self.take()?
            .strip_prefix('@')
            .filter(|x| !x.is_empty())
            .ok_or_else(|| "expected global name".into())
    }
    fn ty(&mut self) -> R<Ty<'c>> {
        self.nested_type(0)
    }
    fn nested_type(&mut self, depth: usize) -> R<Ty<'c>> {
        if depth > 64 {
            return Err("type nesting too deep".into());
        }
        let c = self.ctx;
        match self.take()? {
            "void" => Ok(c.void_ty()),
            "float" => Ok(c.float_ty()),
            "double" => Ok(c.double_ty()),
            "ptr" => Ok(c.ptr_ty()),
            "[" => {
                let n = self.take()?.parse().map_err(|_| "bad array length")?;
                self.need("x")?;
                let t = self.nested_type(depth + 1)?;
                if t == c.void_ty() {
                    return Err("void array element".into());
                }
                self.need("]")?;
                Ok(c.array_ty(t, n))
            }
            s => s
                .strip_prefix('i')
                .and_then(|n| n.parse().ok())
                .filter(|n| (1..=128).contains(n))
                .map(|n| c.integer_ty(n))
                .ok_or_else(|| format!("unsupported type {s}")),
        }
    }
    fn data(&mut self) -> R<Ty<'c>> {
        let t = self.ty()?;
        if t == self.ctx.void_ty() {
            return Err("unexpected void".into());
        }
        Ok(t)
    }
    fn align(&mut self) -> R<u32> {
        if !self.eat(",") {
            return Ok(0);
        }
        self.need("align")?;
        self.take()?
            .parse::<u32>()
            .ok()
            .filter(|n| n.is_power_of_two())
            .ok_or_else(|| "invalid alignment".into())
    }
    fn constant(&mut self, t: Ty<'c>, s: &str) -> R<Constant<'c>> {
        use Constant::*;
        let c = self.ctx;
        let bad = || format!("invalid constant {s}");
        Ok(match (t.as_type(), s) {
            (_, "undef") => Undef,
            (_, "poison") => Poison,
            (Type::Pointer(_), "null" | "zeroinitializer") => NullPointer,
            (Type::Pointer(_), s) if s.starts_with('@') && s.len() > 1 => {
                GlobalAddress(c.symbol(&s[1..]))
            }
            (Type::Array(a), "c") => {
                // The array type and element share the context lifetime.
                if unsafe { a.elem() } != c.i8_ty() {
                    return Err(bad());
                }
                let raw = self
                    .take()?
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .ok_or_else(bad)?;
                let mut bytes = Vec::new();
                let mut chars = raw.bytes();
                while let Some(byte) = chars.next() {
                    bytes.push(if byte == b'\\' {
                        let high = chars.next().ok_or_else(bad)?;
                        if high == b'\\' {
                            high
                        } else {
                            let digit = |v: u8| (v as char).to_digit(16).ok_or_else(bad);
                            (digit(high)? * 16 + digit(chars.next().ok_or_else(bad)?)?) as u8
                        }
                    } else {
                        byte
                    });
                }
                if bytes.len() as u64 != a.len() {
                    return Err("string length mismatch".into());
                }
                ByteArray(c.arena.alloc_slice_copy(&bytes))
            }
            (Type::Array(_), "zeroinitializer") => AggregateZero,
            (Type::Array(a), "[") => {
                let mut parts = vec![];
                while !self.eat("]") {
                    if !parts.is_empty() {
                        self.need(",")?
                    }
                    let elem = self.data()?;
                    // Context-owned array types retain their element for the context lifetime.
                    if elem != unsafe { a.elem() } {
                        return Err("array element type mismatch".into());
                    }
                    let token = self.take()?;
                    parts.push(self.constant(elem, token)?);
                }
                if parts.len() as u64 != a.len() {
                    return Err("array length mismatch".into());
                }
                Aggregate(c.arena.alloc_slice_copy(&parts))
            }
            (Type::Integer(i), _) => {
                let bits = i.bits();
                let limit = mask(bits);
                let n = match s {
                    "true" if bits == 1 => 1,
                    "false" if bits == 1 => 0,
                    "zeroinitializer" => 0,
                    _ => {
                        let v = s
                            .trim_start_matches('-')
                            .parse::<u128>()
                            .map_err(|_| bad())?;
                        if v > limit || s.starts_with("--") {
                            return Err(bad());
                        }
                        if s.starts_with('-') {
                            v.wrapping_neg() & limit
                        } else {
                            v
                        }
                    }
                };
                Integer(
                    c.arena
                        .alloc_slice_copy(&n.to_le_bytes()[..bits.div_ceil(8) as usize]),
                )
            }
            (Type::Float | Type::Double, _) => {
                let v = if let Some(hex) = s.strip_prefix("0x") {
                    f64::from_bits(u64::from_str_radix(hex, 16).map_err(|_| bad())?)
                } else if s == "zeroinitializer" {
                    0.
                } else {
                    s.parse::<f64>().map_err(|_| bad())?
                };
                if t == c.float_ty() {
                    Float((v as f32).to_bits())
                } else {
                    Double(v.to_bits())
                }
            }
            _ => return Err(bad()),
        })
    }
    fn module(&mut self) -> R<Module<'c>> {
        let c = self.ctx;
        let mut m = c.create_module("ll");
        while !self.peek().is_empty() {
            if self.eat("source_filename")
                || self.eat("target") && matches!(self.take()?, "triple" | "datalayout")
            {
                self.need("=")?;
                if !self.take()?.starts_with('"') {
                    return Err("expected string".into());
                }
                continue;
            }
            if self.peek().starts_with('@') {
                let name = self.global()?;
                self.need("=")?;
                let external = self.peek() == "external";
                let linkage = self.link();
                let unnamed_address = if self.eat("unnamed_addr") {
                    UnnamedAddress::Global
                } else if self.eat("local_unnamed_addr") {
                    UnnamedAddress::Local
                } else {
                    UnnamedAddress::None
                };
                let constant = self.eat("constant");
                if !constant {
                    self.need("global")?
                }
                let t = self.data()?;
                let init = if external {
                    None
                } else {
                    let token = self.take()?;
                    Some(self.constant(t, token)?)
                };
                let mut g = GlobalVariable::new(c.symbol(name), t, init);
                g.constant = constant;
                g.attributes.unnamed_address = unnamed_address;
                g.attributes.linkage = linkage;
                g.attributes.alignment = self.align()?;
                m.insert_global(g)?;
                continue;
            }
            let decl = self.eat("declare");
            if !decl {
                self.need("define")?
            }
            let linkage = self.link();
            let ret = self.ty()?;
            let name = self.global()?;
            let (args, names, vararg) = self.params()?;
            let mut attrs = FunctionAttributes {
                linkage,
                ..Default::default()
            };
            attrs.properties.no_inline = self.eat("noinline");
            if decl {
                m.insert_declaration(module::FunctionDeclaration {
                    symbol: c.symbol(name),
                    signature: c.function_ty(ret, &args, vararg),
                    attributes: attrs,
                })?;
                continue;
            }
            let mut f = m.append_function_with_signature(name, ret, &args, vararg)?;
            *f.attributes_mut() = attrs;
            self.values.clear();
            let mut slot = 0;
            for (arg, id) in f.parameters().zip(names) {
                let id = id.unwrap_or_else(|| c.arena.alloc_str(&slot.to_string()));
                if id.parse() == Ok(slot) {
                    slot += 1
                }
                self.define(id, arg.value())?;
            }
            self.body(&mut f, slot)?;
        }
        m.verify()?;
        Ok(m)
    }
    fn link(&mut self) -> GlobalLinkage {
        parse_linkage(self.peek())
            .inspect(|_| self.pos += 1)
            .unwrap_or_default()
    }
    fn params(&mut self) -> R<(Vec<Ty<'c>>, Vec<Option<&'s str>>, bool)> {
        self.need("(")?;
        let mut args = vec![];
        let mut names = vec![];
        while !self.eat(")") {
            if !args.is_empty() {
                self.need(",")?
            }
            if self.eat("...") {
                self.need(")")?;
                return Ok((args, names, true));
            }
            args.push(self.data()?);
            names.push(if self.peek().starts_with('%') {
                Some(local(self.take()?)?)
            } else {
                None
            });
        }
        Ok((args, names, false))
    }
    fn define(&mut self, id: &'s str, v: Value<'c>) -> R<()> {
        if let Some(tmp) = self.forward.remove(id) {
            let old = tmp.result().value();
            if old.ty() != v.ty() {
                return Err(format!("type mismatch %{id}"));
            }
            old.replace_all_uses_with(v);
            tmp.erase();
        } else if self.values.contains_key(id) {
            return Err(format!("duplicate %{id}"));
        }
        self.values.insert(id, v);
        Ok(())
    }
    fn value(&mut self, b: BlockRef<'c>, t: Ty<'c>) -> R<Value<'c>> {
        let token = self.take()?;
        if token.starts_with('%') {
            let id = local(token)?;
            if let Some(&v) = self.values.get(id) {
                if v.ty() != t {
                    return Err(format!("type mismatch %{id}"));
                }
                return Ok(v);
            }
            // Temporary definitions allow blocks to occur in arbitrary layout order.
            let tmp = b.append_constant(t, Constant::Undef);
            self.forward.insert(id, tmp);
            let v = tmp.result().value();
            self.values.insert(id, v);
            Ok(v)
        } else {
            Ok(b.append_constant(t, self.constant(t, token)?)
                .result()
                .value())
        }
    }
    fn typed(&mut self, b: BlockRef<'c>) -> R<Value<'c>> {
        let t = self.data()?;
        self.value(b, t)
    }
    fn body(&mut self, f: &mut FunctionMut<'_, 'c>, slot: usize) -> R<()> {
        self.need("{")?;
        let mut labels = HashMap::new();
        let mut phis = HashMap::new();
        let mut branches = vec![];
        let mut b = f.entry();
        loop {
            let label = if self.tokens.get(self.pos + 1).is_some_and(|t| t.1 == ":") {
                let name = self.take()?;
                self.need(":")?;
                name
            } else if b == f.entry() {
                self.ctx.arena.alloc_str(&slot.to_string())
            } else {
                return Err("expected block label".into());
            };
            if labels.insert(label, b).is_some() {
                return Err(format!("duplicate label {label}"));
            }
            let mut at_start = true;
            loop {
                if self.eat("ret") {
                    let v = if self.eat("void") {
                        None
                    } else {
                        Some(self.typed(b)?)
                    };
                    b.set_terminator(Terminator::Return(v));
                    break;
                }
                if self.eat("unreachable") {
                    b.set_terminator(Terminator::Unreachable);
                    break;
                }
                if matches!(self.peek(), "br" | "switch") {
                    let switch = self.take()? == "switch";
                    let cond = if self.peek() == "label" && !switch {
                        None
                    } else {
                        let v = self.typed(b)?;
                        self.need(",")?;
                        if !matches!(v.ty().as_type(), Type::Integer(_))
                            || (!switch && v.ty() != self.ctx.i1_ty())
                        {
                            return Err("bad branch condition".into());
                        }
                        Some(v)
                    };
                    let first = self.dest()?;
                    let mut cases = vec![];
                    if switch {
                        self.need("[")?;
                        while !self.eat("]") {
                            let t = self.data()?;
                            let tok = self.take()?;
                            let Constant::Integer(bytes) = self.constant(t, tok)? else {
                                return Err("expected integer case".into());
                            };
                            let key = number(bytes)?;
                            if Some(t) != cond.map(|v| v.ty())
                                || cases.iter().any(|&(k, _)| k == key)
                            {
                                return Err("invalid switch case".into());
                            }
                            self.need(",")?;
                            cases.push((key, self.dest()?))
                        }
                    }
                    let other = if !switch && cond.is_some() {
                        self.need(",")?;
                        Some(self.dest()?)
                    } else {
                        None
                    };
                    branches.push((b, label, cond, first, other, cases));
                    break;
                }
                let name = if self.peek().starts_with('%') {
                    let n = local(self.take()?)?;
                    self.need("=")?;
                    Some(n)
                } else {
                    None
                };
                if self.eat("phi") {
                    if !at_start || b == f.entry() {
                        return Err("misplaced phi".into());
                    }
                    let t = self.data()?;
                    self.define(name.ok_or("unnamed phi")?, b.append_argument(t).value())?;
                    let mut incoming = HashMap::new();
                    loop {
                        self.need("[")?;
                        let token = self.take()?;
                        self.need(",")?;
                        let pred = local(self.take()?)?;
                        self.need("]")?;
                        incoming.entry(pred).or_insert_with(Vec::new).push(token);
                        if !self.eat(",") {
                            break;
                        }
                    }
                    phis.entry(b).or_insert_with(Vec::new).push((t, incoming));
                    continue;
                }
                at_start = false;
                let op = self.instruction(b)?;
                let v = op.result().value();
                if let Some(id) = name {
                    if v.ty() == self.ctx.void_ty() {
                        return Err("named void instruction".into());
                    }
                    self.define(id, v)?;
                    op.set_symbol(Some(self.ctx.symbol(id)));
                } else if v.ty() != self.ctx.void_ty() && !matches!(op.kind(), OpKind::Call(_)) {
                    return Err("missing result name".into());
                }
            }
            if self.eat("}") {
                break;
            }
            b = self.ctx.create_block();
            f.append_block(b);
        }
        if let Some(id) = self.forward.keys().next() {
            return Err(format!("undefined %{id}"));
        }
        // Resolve phi inputs in their predecessor, after all definitions exist.
        for (src, pred, cond, first, other, cases) in branches {
            let mut edge = |name: &str| -> R<Edge<'c>> {
                let dst = *labels
                    .get(name)
                    .ok_or_else(|| format!("unknown block %{name}"))?;
                let mut args = vec![];
                if let Some(list) = phis.get_mut(&dst) {
                    for (t, map) in list {
                        let token = map
                            .get_mut(pred)
                            .and_then(Vec::pop)
                            .ok_or_else(|| format!("missing phi input from %{pred}"))?;
                        let v = if token.starts_with('%') {
                            *self
                                .values
                                .get(local(token)?)
                                .filter(|v| v.ty() == *t)
                                .ok_or_else(|| format!("invalid phi input {token}"))?
                        } else {
                            src.append_constant(*t, self.constant(*t, token)?)
                                .result()
                                .value()
                        };
                        args.push(v);
                    }
                }
                Ok(dst.edge(&args))
            };
            let default = edge(first)?;
            match (cond, other) {
                (None, _) => src.set_terminator(Terminator::Branch(default)),
                (Some(condition), Some(no)) => src.set_terminator(Terminator::Conditional {
                    condition,
                    yes: default,
                    no: edge(no)?,
                }),
                (Some(v), None) => {
                    let mut out = vec![];
                    for (k, d) in cases {
                        out.push((k, edge(d)?))
                    }
                    src.set_switch(v, default, &out)
                }
            }
        }
        if phis
            .values()
            .flatten()
            .any(|(_, m)| m.values().any(|a| !a.is_empty()))
        {
            return Err("extra phi input".into());
        }
        Ok(())
    }
    fn dest(&mut self) -> R<&'s str> {
        self.need("label")?;
        local(self.take()?)
    }
    fn instruction(&mut self, b: BlockRef<'c>) -> R<Op<'c>> {
        let c = self.ctx;
        let word = self.take()?;
        if let Some(kind) = parse_binary(word) {
            let mut flags = 0;
            while matches!(self.peek(), "nuw" | "nsw" | "exact") {
                let flag = match (kind, self.take()?) {
                    (BinOp::SDiv | BinOp::UDiv | BinOp::LShr | BinOp::AShr, "exact") => 1,
                    (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl, "nuw") => 1,
                    (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl, "nsw") => 2,
                    _ => return Err("invalid binary flag".into()),
                };
                if flags & flag != 0 {
                    return Err("duplicate binary flag".into());
                }
                flags |= flag;
            }
            let x = self.typed(b)?;
            self.need(",")?;
            let y = self.value(b, x.ty())?;
            if !matches!(
                (word.starts_with('f'), x.ty().as_type()),
                (true, Type::Float | Type::Double) | (false, Type::Integer(_))
            ) {
                return Err("bad binary type".into());
            }
            let op = b.append_binary(kind, x, y);
            op.set_flags(flags);
            return Ok(op);
        }
        if let Some(kind) = parse_cast(word) {
            let v = self.typed(b)?;
            self.need("to")?;
            return Ok(b.append_cast(kind, v, self.data()?));
        }
        Ok(match word {
            "icmp" | "fcmp" => {
                let p = self.take()?;
                let x = self.typed(b)?;
                self.need(",")?;
                let y = self.value(b, x.ty())?;
                match (word, x.ty().as_type()) {
                    ("icmp", Type::Integer(_) | Type::Pointer(_)) => {
                        b.append_icmp(parse_icmp(p).ok_or("bad icmp predicate")?, x, y)
                    }
                    ("fcmp", Type::Float | Type::Double) => {
                        b.append_fcmp(parse_fcmp(p).ok_or("bad fcmp predicate")?, x, y)
                    }
                    _ => return Err("bad comparison type".into()),
                }
            }
            "freeze" => b.append_freeze(self.typed(b)?),
            "fneg" => {
                let v = self.typed(b)?;
                if !matches!(v.ty().as_type(), Type::Float | Type::Double) {
                    return Err("bad fneg type".into());
                }
                b.append_fneg(v)
            }
            "select" => {
                let v = self.typed(b)?;
                self.need(",")?;
                let x = self.typed(b)?;
                self.need(",")?;
                let y = self.typed(b)?;
                if v.ty() != c.i1_ty() || x.ty() != y.ty() {
                    return Err("bad select types".into());
                }
                b.append_select(v, x, y)
            }
            "alloca" => {
                let t = self.data()?;
                let count = if self.peek() == ","
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.1 != "align")
                {
                    self.take()?;
                    self.index(b)?
                } else {
                    b.append_constant(c.i32_ty(), Constant::Integer(&1u32.to_le_bytes()))
                        .result()
                        .value()
                };
                b.append_alloca(t, count, self.align()?)
            }
            "load" => {
                let vol = self.eat("volatile");
                let t = self.data()?;
                self.need(",")?;
                let ptr = pointer(self.typed(b)?)?;
                b.append_load(ptr, t, self.align()?, vol)
            }
            "store" => {
                let vol = self.eat("volatile");
                let v = self.typed(b)?;
                self.need(",")?;
                let ptr = pointer(self.typed(b)?)?;
                b.append_store(ptr, v, self.align()?, vol)
            }
            "getelementptr" => {
                let flags = self.eat("inbounds") as u64;
                let t = self.data()?;
                self.need(",")?;
                let ptr = pointer(self.typed(b)?)?;
                let mut idx = vec![];
                while self.eat(",") {
                    idx.push(self.index(b)?)
                }
                b.append_gep(t, ptr, &idx, flags)
            }
            "call" | "tail" | "musttail" | "notail" => {
                if word != "call" {
                    self.need("call")?
                }
                let ret = self.ty()?;
                let sig = if self.peek() == "(" {
                    let (fixed, _, var) = self.params()?;
                    Some((fixed, var))
                } else {
                    None
                };
                let indirect = if self.peek().starts_with('%') {
                    Some(self.value(b, c.ptr_ty())?)
                } else {
                    None
                };
                let name = if indirect.is_none() {
                    self.global()?
                } else {
                    ""
                };
                self.need("(")?;
                let mut args = vec![];
                while !self.eat(")") {
                    if !args.is_empty() {
                        self.need(",")?
                    }
                    args.push(self.typed(b)?)
                }
                let op = if let Some(v) = indirect {
                    b.append_indirect_call(v, ret, &args)
                } else {
                    b.append_call(name, ret, &args)
                };
                if let Some((fixed, var)) = sig {
                    if !args
                        .iter()
                        .take(fixed.len())
                        .map(|v| v.ty())
                        .eq(fixed.iter().copied())
                        || (!var && fixed.len() != args.len())
                    {
                        return Err("call signature mismatch".into());
                    }
                    if var {
                        op.set_variadic_fixed_count(fixed.len())
                    }
                }
                op.set_tail_call_kind(match word {
                    "tail" => TailCallKind::Tail,
                    "musttail" => TailCallKind::MustTail,
                    "notail" => TailCallKind::NoTail,
                    _ => TailCallKind::None,
                });
                op
            }
            _ => return Err(format!("unsupported instruction {word}")),
        })
    }
    fn index(&mut self, b: BlockRef<'c>) -> R<Value<'c>> {
        let v = self.typed(b)?;
        if matches!(v.ty().as_type(), Type::Integer(_)) {
            Ok(v)
        } else {
            Err("expected integer index".into())
        }
    }
}
