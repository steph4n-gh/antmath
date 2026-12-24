//! Secret booleans.
//!
//! SPEC.md §7 lets only these affect a branch or an address: the public key, the input, the claim,
//! which ternary draws were repeated, the verdicts of an attempt's steps 3 to 5, and a state that
//! has passed the guard.

use std::hint::black_box;
use std::ops::{BitAnd, BitOr, Not};

/// A secret boolean, held as a mask of all zeros or all ones.
///
/// The mask passes through [`black_box`], which discourages the optimiser from turning it back into
/// a branch. The language does not guarantee that, so the taint run checks the machine code.
#[derive(Clone, Copy)]
pub struct Choice(i64);

impl Choice {
    pub const TRUE: Self = Self(-1);

    /// Whether `x` is negative.
    pub fn negative(x: i64) -> Self {
        Self(black_box(x >> 63))
    }

    /// Whether `x` is odd.
    pub fn odd(x: u64) -> Self {
        Self::negative((x << 63) as i64)
    }

    pub fn select(self, if_true: i64, if_false: i64) -> i64 {
        if_false ^ (self.0 & (if_true ^ if_false))
    }

    pub fn select_u128(self, if_true: u128, if_false: u128) -> u128 {
        if_false ^ (self.0 as i128 as u128 & (if_true ^ if_false))
    }

    /// Makes the boolean public, so that code may branch on it.
    pub fn declassify(self) -> bool {
        #[cfg(feature = "ct-valgrind")]
        {
            crate::valgrind_ct::declassify_bool(self.0 != 0)
        }
        #[cfg(not(feature = "ct-valgrind"))]
        {
            self.0 != 0
        }
    }
}

impl Not for Choice {
    type Output = Self;

    fn not(self) -> Self {
        Self(!self.0)
    }
}

impl BitAnd for Choice {
    type Output = Self;

    fn bitand(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }
}

impl BitOr for Choice {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
}

/// Many range checks with one verdict, which does not show which of them failed.
pub struct RangeChecks {
    /// Negative once any check has failed.
    slack: i32,
}

impl RangeChecks {
    pub fn new() -> Self {
        Self { slack: 0 }
    }

    /// Requires that `low <= value <= high`.
    pub fn within(&mut self, value: i32, low: i32, high: i32) {
        self.slack |= (value - low) | (high - value);
    }

    /// Requires that `value` keeps `margin` from the ends of `width`, which means that it lies in
    /// `margin..width - margin` (SPEC.md §7, step 5).
    pub fn keeps_from_ends(&mut self, value: i32, margin: i32, width: i32) {
        self.within(value, margin, width - margin - 1);
    }

    pub fn passed(self) -> Choice {
        !Choice::negative(self.slack as i64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guard_bands_are_half_open() {
        for value in -2..12 {
            let mut checks = RangeChecks::new();
            checks.keeps_from_ends(value, 2, 10);
            checks.keeps_from_ends(5, 2, 10);
            assert_eq!(checks.passed().declassify(), (2..8).contains(&value));
        }
    }
}
