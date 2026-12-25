use super::ops::{BinOp, IntPredicate, Op, OpKind};

impl OpKind<'_> {
    /// Check for Scalar CSE ONLY
    pub fn is_cse_candidate(&self) -> bool {
        matches!(
            self,
            Self::Constant(_)
                | Self::Binary(_) // FAST MATH Skip NaN or other exception
                | Self::Cast(_)
                | Self::FNeg
                | Self::GetElementPtr(_)
                | Self::Select
                | Self::ICmp(_)
                | Self::FCmp(_)
                | Self::ExtractValue(_)
                | Self::InsertValue(_)
                | Self::ExtractElement
                | Self::InsertElement
                | Self::ShuffleVector
                | Self::BitExtract
                | Self::BitInsert
        )
    }

    pub fn is_commutative(&self) -> bool {
        match self {
            Self::Binary(BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor) => true,
            Self::ICmp(IntPredicate::Eq | IntPredicate::Ne) => true,
            _ => false,
        }
    }

    pub fn is_constant_like(&self) -> bool {
        matches!(self, Self::Constant(_))
    }
}

impl Op<'_> {
    pub fn is_cse_candidate(self) -> bool {
        self.kind().is_cse_candidate()
    }

    pub fn is_commutative(self) -> bool {
        self.kind().is_commutative()
    }

    pub fn is_constant_like(self) -> bool {
        self.kind().is_constant_like()
    }
}
