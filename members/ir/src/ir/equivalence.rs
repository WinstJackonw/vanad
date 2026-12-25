use std::hash::{Hash, Hasher};

use super::ops::Op;

pub struct OperationEquivalence;

/// No Location Checking, No MemoryEffect
impl OperationEquivalence {
    pub fn is_equivalent<'a>(lhs: Op<'a>, rhs: Op<'a>) -> bool {
        if lhs.kind() != rhs.kind()
            || lhs.result().value().ty() != rhs.result().value().ty()
            || lhs.flags() != rhs.flags()
            || lhs.call_data() != rhs.call_data()
        {
            return false;
        }
        let mut lhs_operands = lhs.operands();
        let mut rhs_operands = rhs.operands();
        let count = lhs_operands.len();
        if count != rhs_operands.len() {
            return false;
        }
        if lhs.is_commutative() && count == 2 {
            let lhs_first = lhs_operands.next().unwrap().value();
            let lhs_second = lhs_operands.next().unwrap().value();
            let rhs_first = rhs_operands.next().unwrap().value();
            let rhs_second = rhs_operands.next().unwrap().value();
            (lhs_first == rhs_first && lhs_second == rhs_second)
                || (lhs_first == rhs_second && lhs_second == rhs_first)
        } else {
            lhs_operands
                .zip(rhs_operands)
                .all(|(lhs, rhs)| lhs.value() == rhs.value())
        }
    }

    pub fn hash<H: Hasher>(op: Op<'_>, state: &mut H) {
        op.kind().hash(state);
        op.result().value().ty().hash(state);
        op.flags().hash(state);
        op.call_data().hash(state);
        let mut operands = op.operands();
        let count = operands.len();
        count.hash(state);
        if op.is_commutative() && count == 2 {
            let first = operands.next().unwrap().value();
            let second = operands.next().unwrap().value();
            let (first, second) = if first.identity() <= second.identity() {
                (first, second)
            } else {
                (second, first)
            };
            first.hash(state);
            second.hash(state);
        } else {
            for operand in operands {
                operand.value().hash(state);
            }
        }
    }
}
