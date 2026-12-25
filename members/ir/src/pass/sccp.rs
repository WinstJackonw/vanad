//! Sparse conditional constant propagation for scalar integers up to 128 bits and f32.
use crate::{
    BinOp, BlockRef, Constant, FloatPredicate, Function, IntPredicate, Op, OpKind, Operand,
    Terminator, Type, User, Value,
    analysis::{FunctionAnalysisManager, FunctionPass, PreservedAnalyses},
};
use hashbrown::{HashMap, HashSet};

pub struct Sccp;

#[derive(Clone, Copy, Default, PartialEq)]
enum Fact {
    #[default]
    Unknown,
    Literal(u128),
    // Bitwise equality keeps signed zeros distinct and identical NaNs stable.
    Float(u32),
    Varying,
}
use Fact::*;

impl Fact {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Unknown, x) | (x, Unknown) => x,
            _ if self == other => self,
            _ => Varying,
        }
    }
}

fn fold_float(kind: OpKind, x: u32, y: u32) -> Fact {
    let (a, b) = (f32::from_bits(x), f32::from_bits(y));
    match kind {
        OpKind::Binary(op) => {
            use BinOp::*;
            let result = match op {
                FAdd => a + b,
                FSub => a - b,
                FMul => a * b,
                FDiv => a / b,
                FRem => a % b,
                _ => return Varying,
            };
            // Use a deterministic quiet NaN for arithmetic results.
            Float(if result.is_nan() {
                0x7fc0_0000
            } else {
                result.to_bits()
            })
        }
        OpKind::FCmp(p) => {
            use FloatPredicate::*;
            let unordered = a.is_nan() || b.is_nan();
            Literal(match p {
                False => false,
                True => true,
                Ord => !unordered,
                Uno => unordered,
                Oeq => a == b,
                One => !unordered && a != b,
                Olt => a < b,
                Ole => a <= b,
                Ogt => a > b,
                Oge => a >= b,
                Ueq => unordered || a == b,
                Une => a != b,
                Ult => unordered || a < b,
                Ule => unordered || a <= b,
                Ugt => unordered || a > b,
                Uge => unordered || a >= b,
            } as u128)
        }
        _ => Varying,
    }
}

fn width(v: Value) -> Option<u32> {
    match v.ty().as_type() {
        Type::Integer(i) if i.bits() <= 128 => Some(i.bits()),
        _ => None,
    }
}

#[derive(Default)]
struct Solver<'a> {
    facts: HashMap<Value<'a>, Fact>,
    live: HashSet<BlockRef<'a>>,
    work: Vec<User<'a>>,
}

impl<'a> Solver<'a> {
    fn get(&self, v: Operand<'a>) -> Fact {
        self.facts.get(&v.value()).copied().unwrap_or_default()
    }

    fn merge(&mut self, v: Value<'a>, incoming: Fact) {
        let old = self.facts.entry(v).or_default();
        let next = old.join(incoming);
        if next != *old {
            *old = next;
            self.work.extend(
                v.uses()
                    .map(Operand::owner)
                    .filter(|u| self.live.contains(&u.block())),
            );
        }
    }

    fn evaluate(&self, op: Op<'a>) -> Fact {
        let result = op.result().value();
        if width(result).is_none() && !matches!(result.ty().as_type(), Type::Float) {
            return Varying;
        };
        if op.flags() != 0 {
            return Varying;
        }
        let mut args = op.operands();
        match op.kind() {
            OpKind::Constant(Constant::Integer(bytes)) => {
                let mut data = [0; 16];
                data[..bytes.len()].copy_from_slice(bytes);
                Literal(u128::from_le_bytes(data))
            }
            OpKind::Constant(Constant::Float(bits)) => Float(*bits),
            OpKind::FNeg => match self.get(args.next().unwrap()) {
                Float(bits) => Float(bits ^ 0x8000_0000),
                Unknown => Unknown,
                _ => Varying,
            },
            OpKind::Select => {
                let mut next = || self.get(args.next().unwrap());
                let (c, x, y) = (next(), next(), next());
                match c {
                    Unknown => Unknown,
                    Literal(0) => y,
                    Literal(_) => x,
                    Varying | Float(_) => x.join(y),
                }
            }
            OpKind::Binary(_) | OpKind::ICmp(_) | OpKind::FCmp(_) => {
                let lhs = args.next().unwrap();
                let rhs = args.next().unwrap();
                let (x, y) = match (self.get(lhs), self.get(rhs)) {
                    (Float(x), Float(y)) => return fold_float(op.kind(), x, y),
                    (Literal(x), Literal(y)) => (x, y),
                    (Varying, _) | (_, Varying) => return Varying,
                    _ => return Unknown,
                };
                if let OpKind::ICmp(p) = op.kind() {
                    use IntPredicate::*;
                    let sign = 1u128 << (width(lhs.value()).unwrap() - 1);
                    let (a, b) = (x ^ sign, y ^ sign);
                    return Literal(match p {
                        Eq => x == y,
                        Ne => x != y,
                        Ult => x < y,
                        Ule => x <= y,
                        Ugt => x > y,
                        Uge => x >= y,
                        Slt => a < b,
                        Sle => a <= b,
                        Sgt => a > b,
                        Sge => a >= b,
                    } as u128);
                }
                let Some(bits) = width(result) else {
                    return Varying;
                };
                use BinOp::*;
                let OpKind::Binary(kind) = op.kind() else {
                    unreachable!()
                };
                let result = match kind {
                    Add => x.wrapping_add(y),
                    Sub => x.wrapping_sub(y),
                    Mul => x.wrapping_mul(y),
                    And => x & y,
                    Or => x | y,
                    Xor => x ^ y,
                    Shl if y < bits.into() => x << y,
                    LShr if y < bits.into() => x >> y,
                    UDiv if y != 0 => x / y,
                    URem if y != 0 => x % y,
                    _ => return Varying,
                };
                Literal(result & (u128::MAX >> (128 - bits)))
            }
            _ => Varying,
        }
    }

    // Edge indices distinguish parallel edges carrying different arguments.
    fn choice(&self, t: Terminator<'a, Operand<'a>>) -> Fact {
        match t {
            Terminator::Conditional { condition, .. } => match self.get(condition) {
                Literal(x) => Literal((x == 0) as u128),
                other => other,
            },
            Terminator::Switch { value, cases, .. } => {
                let key = self.get(value);
                let Literal(x) = key else { return key };
                for (i, (case, _)) in cases.iter().enumerate() {
                    match self.get(*case) {
                        Literal(y) if y == x => return Literal(i as u128 + 1),
                        Literal(_) => {}
                        other => return other,
                    }
                }
                Literal(0)
            }
            _ => Varying,
        }
    }

    fn activate(&mut self, b: BlockRef<'a>) {
        if self.live.insert(b) {
            self.work.push(User::Terminator(b));
            self.work.extend(b.operations().map(User::Op));
        }
    }

    fn solve(&mut self, f: &Function<'a>) {
        for arg in f.parameters() {
            self.merge(arg.value(), Varying)
        }
        self.activate(f.entry());
        while let Some(user) = self.work.pop() {
            match user {
                User::Op(op) => self.merge(op.result().value(), self.evaluate(op)),
                User::Terminator(b) => {
                    let t = b.terminator();
                    let choice = self.choice(t);
                    if choice == Unknown {
                        continue;
                    }
                    // Revisit executable edges when their arguments change.
                    for (i, e) in t.successor_edges().enumerate() {
                        if matches!(choice,Literal(n) if n!=i as u128) {
                            continue;
                        }
                        for (arg, &input) in e.destination.arguments().zip(e.arguments) {
                            self.merge(arg.value(), self.get(input))
                        }
                        self.activate(e.destination);
                    }
                }
            }
        }
    }
}

impl FunctionPass for Sccp {
    fn run_with_analyses<'a>(
        &mut self,
        f: &mut Function<'a>,
        _: &mut FunctionAnalysisManager<'a>,
    ) -> PreservedAnalyses {
        let mut solver = Solver::default();
        solver.solve(f);
        let mut preserved = PreservedAnalyses::All;
        // Resolve branches before changing any operands used by the solver.
        for &b in f.blocks() {
            if !solver.live.contains(&b) {
                continue;
            }
            let t = b.terminator();
            if let Literal(i) = solver.choice(t) {
                let edge = t.successor(i as usize).unwrap();
                let args: Vec<_> = edge.arguments.iter().map(|u| u.value()).collect();
                b.set_terminator(Terminator::Branch(edge.destination.edge(&args)));
                preserved = PreservedAnalyses::None;
            }
        }
        for (v, fact) in solver.facts {
            let bytes;
            let constant = match fact {
                Float(bits) => Constant::Float(bits),
                Literal(x) => {
                    bytes = x.to_le_bytes();
                    Constant::Integer(&bytes[..width(v).unwrap().div_ceil(8) as usize])
                }
                _ => continue,
            };
            let op = v.get_defining_op();
            if op.is_some_and(|o| matches!(o.kind(), OpKind::Constant(_))) {
                continue;
            }
            if !v.use_empty() {
                let b = v.block();
                let c = b.insert_constant(v.ty(), constant, op.or_else(|| b.operations().next()));
                v.replace_all_uses_with(c.result().value());
            } else if op.is_none() {
                continue;
            }
            if let Some(o) = op {
                o.erase()
            }
            if matches!(preserved, PreservedAnalyses::All) {
                preserved = PreservedAnalyses::Cfg
            }
        }
        preserved
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Context;
    use pin_init::PtrPinWith;
    fn byte(b: BlockRef, x: u8) -> Value {
        b.append_constant(b.context().i8_ty(), Constant::Integer(&[x]))
            .result()
            .value()
    }

    #[test]
    fn parallel_edges() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let b = ctx.create_block();
        let end = ctx.create_block();
        let arg = end.append_argument(ctx.i8_ty()).value();
        let x = byte(b, 255);
        let y = byte(b, 1);
        let sum = b.append_binary(BinOp::Add, x, y).result().value();
        let condition = b.append_icmp(IntPredicate::Eq, sum, y).result().value();
        b.set_terminator(Terminator::Conditional {
            condition,
            yes: end.edge(&[x]),
            no: end.edge(&[sum]),
        });
        end.set_terminator(Terminator::Return(Some(arg)));
        let mut f = Function::new(ctx.symbol("parallel"), ctx.i8_ty(), b);
        f.append_block(end);
        Sccp.run(&mut f);
        f.verify().unwrap();
        assert!(matches!(b.terminator(), Terminator::Branch(_)));
        let Terminator::Return(Some(v)) = end.terminator() else {
            panic!()
        };
        assert_eq!(
            v.value().get_defining_op().unwrap().kind(),
            OpKind::Constant(&Constant::Integer(&[0]))
        );
        assert!(matches!(
            Sccp.run_with_analyses(&mut f, &mut Default::default()),
            PreservedAnalyses::All
        ));
    }

    #[test]
    fn backedge_invalidates_constant() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let b = ctx.create_block();
        let header = ctx.create_block();
        let end = ctx.create_block();
        let arg = header.append_argument(ctx.i8_ty()).value();
        let x = byte(b, 0);
        let y = byte(b, 1);
        b.set_terminator(Terminator::Branch(header.edge(&[x])));
        let condition = header
            .append_icmp(IntPredicate::Eq, arg, x)
            .result()
            .value();
        header.set_terminator(Terminator::Conditional {
            condition,
            yes: header.edge(&[y]),
            no: end.edge(&[]),
        });
        end.set_terminator(Terminator::Return(Some(arg)));
        let mut f = Function::new(ctx.symbol("loop"), ctx.i8_ty(), b);
        f.append_block(header);
        f.append_block(end);
        Sccp.run(&mut f);
        f.verify().unwrap();
        assert!(matches!(
            header.terminator(),
            Terminator::Conditional { .. }
        ));
    }

    fn float(b: BlockRef, x: f32) -> Value {
        b.append_constant(b.context().float_ty(), Constant::Float(x.to_bits()))
            .result()
            .value()
    }

    #[test]
    fn float_arithmetic() {
        use BinOp::*;
        let ctx = Box::pin_with(Context::new()).unwrap();
        for (kind, a, b, expected) in [
            (FAdd, 16777216., 1., 16777216_f32),
            (FSub, 1., 2.5, -1.5),
            (FMul, -2., 0., -0.),
            (FDiv, 1., -0., f32::NEG_INFINITY),
            (FRem, -5.5, 2., -1.5),
            (FDiv, 0., 0., f32::from_bits(0x7fc00000)),
        ] {
            let block = ctx.create_block();
            let v = block
                .append_binary(kind, float(block, a), float(block, b))
                .result()
                .value();
            let mut f = Function::single("arith", block, Some(v));
            Sccp.run(&mut f);
            f.verify().unwrap();
            assert_eq!(
                f.returned().unwrap().get_defining_op().unwrap().kind(),
                OpKind::Constant(&Constant::Float(expected.to_bits()))
            );
        }
    }

    #[test]
    fn unordered_branch_propagates_nan_payload() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let b = ctx.create_block();
        let end = ctx.create_block();
        let arg = end.append_argument(ctx.float_ty()).value();
        let nan = float(b, f32::from_bits(0x7fc01234));
        let zero = float(b, 0.);
        let neg = b.append_fneg(nan).result().value();
        let condition = b
            .append_fcmp(FloatPredicate::Uno, neg, zero)
            .result()
            .value();
        b.set_terminator(Terminator::Conditional {
            condition,
            yes: end.edge(&[neg]),
            no: end.edge(&[zero]),
        });
        end.set_terminator(Terminator::Return(Some(arg)));
        let mut f = Function::new(ctx.symbol("unordered"), ctx.float_ty(), b);
        f.append_block(end);
        Sccp.run(&mut f);
        f.verify().unwrap();
        assert!(matches!(b.terminator(), Terminator::Branch(_)));
        let Terminator::Return(Some(v)) = end.terminator() else {
            panic!()
        };
        assert_eq!(
            v.value().get_defining_op().unwrap().kind(),
            OpKind::Constant(&Constant::Float(0xffc01234))
        );
    }

    #[test]
    fn select_preserves_signed_zero() {
        let ctx = Box::pin_with(Context::new()).unwrap();
        let b = ctx.create_block();
        let c = b.append_argument(ctx.i1_ty()).value();
        let v = b
            .append_select(c, float(b, 0.), float(b, -0.))
            .result()
            .value();
        let mut f = Function::single("zeros", b, Some(v));
        Sccp.run(&mut f);
        assert_eq!(f.returned(), Some(v));
    }
}
