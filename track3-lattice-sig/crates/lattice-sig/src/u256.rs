//! Integers modulo 2²⁵⁶.
//!
//! The function's modulus Q divides 2²⁵⁶, so its scalars are computed here and then truncated.
//! Every operator wraps. Shift counts are public, and no other operand affects a branch or an
//! address, except in comparisons.

use std::ops::{Add, Mul, Shl, Shr, Sub};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(test, derive(PartialOrd, Ord))]
pub struct U256 {
    pub high: u128,
    pub low: u128,
}

impl U256 {
    pub const ZERO: Self = Self { low: 0, high: 0 };
    pub const ONE: Self = Self { low: 1, high: 0 };

    pub fn from_le_bytes(bytes: &[u8; 32]) -> Self {
        let (mut low, mut high) = ([0; 16], [0; 16]);
        low.copy_from_slice(&bytes[..16]);
        high.copy_from_slice(&bytes[16..]);
        Self {
            low: u128::from_le_bytes(low),
            high: u128::from_le_bytes(high),
        }
    }

    pub fn to_le_bytes(self) -> [u8; 32] {
        let mut bytes = [0; 32];
        bytes[..16].copy_from_slice(&self.low.to_le_bytes());
        bytes[16..].copy_from_slice(&self.high.to_le_bytes());
        bytes
    }

    /// The whole product of two 128-bit numbers.
    pub fn product(a: u128, b: u128) -> Self {
        let (a0, a1) = (a as u64 as u128, a >> 64);
        let (b0, b1) = (b as u64 as u128, b >> 64);
        let middle = Self::from(a0 * b1) + Self::from(a1 * b0);
        Self {
            low: a0 * b0,
            high: a1 * b1,
        } + (middle << 64)
    }

    /// The remainder modulo 2^`bits`, for `bits` from 1 to 256.
    pub fn truncate(self, bits: u32) -> Self {
        (self << (256 - bits)) >> (256 - bits)
    }

    /// Rounds down to a multiple of 2^`bits`.
    pub fn round_down(self, bits: u32) -> Self {
        (self >> bits) << bits
    }

    /// The `count` bits that begin at bit `start`, for `count` below 64.
    pub fn bits(self, start: u32, count: u32) -> u64 {
        (self >> start).low as u64 & ((1 << count) - 1)
    }

    /// The floor of a quotient, for public numbers only.
    #[cfg(test)]
    pub fn div_vartime(self, divisor: u64) -> Self {
        let divisor = u128::from(divisor);
        let (mut quotient, mut remainder) = (Self::ZERO, 0);
        for shift in [192, 128, 64, 0] {
            let dividend = (remainder << 64) | (self >> shift).truncate(64).low;
            quotient = (quotient << 64) + Self::from(dividend / divisor);
            remainder = dividend % divisor;
        }
        quotient
    }
}

impl From<u128> for U256 {
    fn from(low: u128) -> Self {
        Self { low, high: 0 }
    }
}

impl From<u64> for U256 {
    fn from(x: u64) -> Self {
        Self {
            low: x as u128,
            high: 0,
        }
    }
}

impl From<i64> for U256 {
    fn from(x: i64) -> Self {
        let x = x as i128;
        Self {
            low: x as u128,
            high: (x >> 127) as u128,
        }
    }
}

impl Add for U256 {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        let (low, carry) = self.low.overflowing_add(other.low);
        let high = self
            .high
            .wrapping_add(other.high)
            .wrapping_add(carry as u128);
        Self { low, high }
    }
}

impl Sub for U256 {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        let (low, borrow) = self.low.overflowing_sub(other.low);
        let high = self
            .high
            .wrapping_sub(other.high)
            .wrapping_sub(borrow as u128);
        Self { low, high }
    }
}

impl Mul for U256 {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        let Self { low, high } = Self::product(self.low, other.low);
        let high = high
            .wrapping_add(self.low.wrapping_mul(other.high))
            .wrapping_add(self.high.wrapping_mul(other.low));
        Self { low, high }
    }
}

impl Shl<u32> for U256 {
    type Output = Self;

    fn shl(self, count: u32) -> Self {
        if count == 0 {
            self
        } else if count < 128 {
            Self {
                low: self.low << count,
                high: (self.high << count) | (self.low >> (128 - count)),
            }
        } else {
            Self {
                low: 0,
                high: self.low << (count - 128),
            }
        }
    }
}

impl Shr<u32> for U256 {
    type Output = Self;

    fn shr(self, count: u32) -> Self {
        if count == 0 {
            self
        } else if count < 128 {
            Self {
                low: (self.low >> count) | (self.high << (128 - count)),
                high: self.high >> count,
            }
        } else {
            Self {
                low: self.high >> (count - 128),
                high: 0,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn carries_cross_the_halves() {
        let max = U256::from(u128::MAX);
        assert_eq!(max + U256::ONE, U256::ONE << 128);
        assert_eq!(U256::ZERO - U256::ONE, U256::from(-1i64));
        assert_eq!(max * max, U256::ONE - (U256::ONE << 129));
        assert_eq!(U256::from(-3i64) * U256::from(-5i64), U256::from(15u64));
    }

    #[test]
    fn shifts_agree_with_doubling_and_halving() {
        let x = U256::product(0x0123_4567_89ab_cdef_0f1e_2d3c_4b5a_6979, u128::MAX - 58);
        let (mut doubled, mut halved) = (x, x);
        for count in 0..256 {
            assert_eq!((x << count, x >> count), (doubled, halved));
            (doubled, halved) = (doubled + doubled, halved.div_vartime(2));
        }
    }
}
