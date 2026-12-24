//! Arithmetic modulo q = 2⁴⁸ − 5·2²⁷ + 1 in pure 64-bit / 32-bit integers.
//!
//! Uses:
//! - Signed 64-bit Shoup multiplication for the in-place 2-pass radix-16 NTT/INTT.
//! - 27-bit split Montgomery representation (`q ≡ 1 mod 2²⁷`) for batched matrix-vector
//!   inner products, with an isolated AArch64 NEON (`vmlal_n_u32`) kernel and an identical
//!   portable fallback. Zero floating-point instructions, zero secret-dependent branches.

use std::ops::{Add, Mul, Sub};

use super::{centre, raise};
use crate::params::PRIME;

/// The name of the arithmetic backend, printed by benchmarks.
#[cfg(target_arch = "aarch64")]
pub const BACKEND: &str = "integer+neon";
/// The name of the arithmetic backend, printed by benchmarks.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
pub const BACKEND: &str = "wasm-simd128";
/// The name of the arithmetic backend, printed by benchmarks.
#[cfg(all(target_arch = "wasm32", not(target_feature = "simd128")))]
pub const BACKEND: &str = "portable";
/// The name of the arithmetic backend, printed by benchmarks.
#[cfg(not(any(target_arch = "aarch64", target_arch = "wasm32")))]
pub const BACKEND: &str = "integer";

/// Mask for the low 27 bits.
pub const MASK27: u64 = (1 << 27) - 1;
/// q >> 27 = 2²¹ − 5 = 2,097,147 (since q = 2⁴⁸ − 5·2²⁷ + 1 ≡ 1 mod 2²⁷).
pub const Q_HI: u64 = (PRIME >> 27) as u64;

const _: () = assert!((PRIME as u64) & MASK27 == 1);
const _: () = assert!((Q_HI << 27) + 1 == PRIME as u64);

/// Any representative of a residue modulo q.
#[derive(Clone, Copy)]
pub struct Fq(pub i64);

impl Fq {
    pub const ZERO: Self = Self(0);

    /// Takes an integer of size at most q.
    #[inline(always)]
    pub const fn new(x: i64) -> Self {
        Self(x)
    }

    /// The canonical representative in `0..q`, valid for `|self.0| < 4096 * q`.
    #[inline(always)]
    pub fn canonical(self) -> i64 {
        // q is so close to 2⁴⁸ that dividing by 2⁴⁸ leaves a remainder in -q..q.
        let quotient = (self.0 + (1 << 47)) >> 48;
        raise(self.0 - quotient * PRIME)
    }
}

impl Add for Fq {
    type Output = Self;

    #[inline(always)]
    fn add(self, other: Self) -> Self {
        Self(self.0 + other.0)
    }
}

impl Sub for Fq {
    type Output = Self;

    #[inline(always)]
    fn sub(self, other: Self) -> Self {
        Self(self.0 - other.0)
    }
}

/// A public constant w, with ⌊2⁶⁴·w/q⌋ precomputed for Shoup's multiplication.
#[derive(Clone, Copy)]
pub struct Constant {
    pub value: i64,
    pub ratio: i64,
}

impl Constant {
    /// Takes an integer in `0..q`.
    pub const fn new(w: i64) -> Self {
        let value = centre(w);
        let ratio = (((value as i128) << 64) / PRIME as i128) as i64;
        Self { value, ratio }
    }
}

/// Exact signed 64×64 -> upper 64 bits `((a as i128 * b as i128) >> 64) as i64` using only
/// native 64-bit integer operations (avoids out-of-line `__multi3` 128-bit software-multiply
/// calls and shadow-stack spills on 32-bit targets like `wasm32`).
#[cfg(any(target_arch = "wasm32", test))]
#[inline(always)]
fn mulhi_i64(a: i64, b: i64) -> i64 {
    let ah = a >> 32;
    let al = (a as u32) as u64;
    let bh = b >> 32;
    let bl = (b as u32) as u64;

    let p0 = al * bl;
    let t = ah.wrapping_mul(bl as i64).wrapping_add((p0 >> 32) as i64);
    let t_hi = t >> 32;
    let t_lo = (t as u32) as i64;
    let s = (al as i64).wrapping_mul(bh).wrapping_add(t_lo);
    ah.wrapping_mul(bh).wrapping_add(t_hi).wrapping_add(s >> 32)
}

impl Mul<Constant> for Fq {
    type Output = Self;

    /// The result has size below 2q, whatever the size of `self`.
    #[inline(always)]
    fn mul(self, w: Constant) -> Self {
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        let a = std::hint::black_box(self.0);
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        let a = self.0;

        #[cfg(target_arch = "wasm32")]
        let quotient = mulhi_i64(a, w.ratio);
        #[cfg(not(target_arch = "wasm32"))]
        let quotient = ((a as i128 * w.ratio as i128) >> 64) as i64;
        let product = a.wrapping_mul(w.value);
        Self(product.wrapping_sub(quotient.wrapping_mul(PRIME)))
    }
}

/// A canonical residue in `[0, q)` split at bit 27: `lo = x & (2²⁷ - 1)`, `hi = x >> 27`.
///
/// Used for 27-bit Montgomery matrix-vector products (`lo < 2²⁷`, `hi < 2²¹`).
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct SplitWord {
    pub lo: u32,
    pub hi: u32,
}

impl SplitWord {
    /// Splits a canonical residue `x ∈ [0, q)`.
    #[inline(always)]
    pub fn from_canonical(x: i64) -> Self {
        let u = x as u64;
        Self {
            lo: (u & MASK27) as u32,
            hi: (u >> 27) as u32,
        }
    }
}

/// Reduces `(lo + 2²⁷·mid + 2⁵⁴·hi) · 2⁻⁵⁴ mod q` into `(0, 2q)`.
///
/// Valid for sums of up to 40 products of canonical `[0, q)` residues.
#[inline(always)]
pub fn redc_27(lo: u64, mid: u64, hi: u64) -> i64 {
    let m1 = lo & MASK27;
    let t1 = (mid + (lo >> 27)) as i64 - (m1 * Q_HI) as i64;
    let m2 = (t1 as u64) & MASK27;
    let t2 = hi as i64 + (t1 >> 27) - (m2 * Q_HI) as i64;
    t2 + PRIME
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn representatives_near_multiples_of_the_prime_are_reduced() {
        for multiple in -4096..4096 {
            for x in [-2, -1, 0, 1, PRIME / 2, PRIME / 2 + 1] {
                assert_eq!(Fq(multiple * PRIME + x).canonical(), x.rem_euclid(PRIME));
            }
        }
    }

    #[test]
    fn redc_27_matches_exact_modular_arithmetic() {
        // Test worst-case sum of 37 maximal products (q-1)*(q-1).
        let max_w = SplitWord::from_canonical(PRIME - 1);
        let (mut lo, mut mid, mut hi) = (0u64, 0u64, 0u64);
        let mut exact = 0i128;
        for _ in 0..37 {
            let zl = max_w.lo as u64;
            let zh = max_w.hi as u64;
            lo += zl * zl;
            mid += 2 * zl * zh;
            hi += zh * zh;
            exact += (PRIME as i128 - 1) * (PRIME as i128 - 1);
        }
        let r = redc_27(lo, mid, hi);
        assert!(r > 0 && r < 2 * PRIME);
        let lhs = ((r as i128) << 54).rem_euclid(PRIME as i128);
        let rhs = exact.rem_euclid(PRIME as i128);
        assert_eq!(lhs, rhs);
    }

    #[test]
    fn mulhi_i64_matches_i128_shift() {
        let edges = [
            i64::MIN,
            i64::MIN + 1,
            -(1i64 << 48),
            -PRIME,
            -1,
            0,
            1,
            PRIME,
            1i64 << 48,
            i64::MAX - 1,
            i64::MAX,
        ];
        for &a in &edges {
            for &b in &edges {
                let expected = ((a as i128 * b as i128) >> 64) as i64;
                assert_eq!(mulhi_i64(a, b), expected, "a={a}, b={b}");
            }
        }
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..10_000 {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let a = s as i64;
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let b = s as i64;
            let expected = ((a as i128 * b as i128) >> 64) as i64;
            assert_eq!(mulhi_i64(a, b), expected);
        }
    }
}
