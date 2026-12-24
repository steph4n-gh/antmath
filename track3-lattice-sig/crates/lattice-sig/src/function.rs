//! The function itself (SPEC.md §4).
//!
//! The input hashes to a vector b modulo Q = 2²⁰⁰. The *value* w is the first m = 4 coefficients
//! of ⟨b, k⟩, and the output is a hash of the leading digits of J·w.
//!
//! `b` is stored pre-extended by `X²⁵⁶ = -1 (mod Q)` across 259 slots in 8 limbs of 25 bits so
//! `Dot` needs no coefficient-map copies and batches 8 responses at once with AArch64 NEON.

use crate::hash::{self, InputHash};
use crate::keys::{PublicKey, SecretKey};
use crate::pack::pack;
use crate::params::{COFACTOR, DIGIT_BITS, MAX_QUOTIENT, RANKS, SCALARS, VALUE_BITS};
use crate::ring::{BATCH, DEGREE, Poly};
use crate::u256::U256;

/// m scalars modulo Q.
pub(crate) type Value = [U256; SCALARS];

/// The length of a scalar's encoding.
pub(crate) const SCALAR_BYTES: usize = 25;

// Each coefficient of b is split into 8 limbs of 25 bits.
// Sum of 36 * 256 = 9216 terms with z <= MAX_QUOTIENT (< 2^23) and limb < 2^25 stays < 2^62 < 2^63,
// so no carries are needed until the end of Dot.
const LIMB_BITS: u32 = 25;
const LIMBS: usize = 8;
const _: () =
    assert!(8 * SCALAR_BYTES as u32 == VALUE_BITS && LIMBS as u32 * LIMB_BITS == VALUE_BITS);
const _: () = assert!((RANKS[6] * DEGREE) as i64 * (MAX_QUOTIENT as i64) < 1 << (63 - LIMB_BITS));

/// The 32 pseudorandom bytes that a key assigns to an input.
///
/// Comparing two outputs with `==` does not take constant time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Output([u8; 32]);

impl Output {
    /// The output's bytes.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl SecretKey {
    /// Computes the output without a proof. This is Evaluate (SPEC.md §4).
    ///
    /// Unlike [`prove`](Self::prove), its timing does not depend on the output.
    #[inline(never)]
    pub fn evaluate(&self, input: &[u8]) -> Output {
        vrf_primitives::set_flags!();
        let input = HashedInput::new(self.public_key(), input);
        input.output(&input.dot(&self.k))
    }
}

/// 16-byte-aligned 8-limb coefficient (32 bytes, zero padding) enabling aligned 128-bit SIMD loads.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct Limbs8([u32; LIMBS]);

/// An input, hashed together with a public key.
pub(crate) struct HashedInput {
    pub hash: InputHash,
    /// Extended `b_l` in 8 limbs of 25 bits (`b_ext[l][m]` for `m in 0..259`):
    /// - `m < 255`: `(-b_l[m + 1]) mod Q`
    /// - `m >= 255`: `b_l[m - 255]`
    ///
    /// So coefficient `i` (`0..4`) of `b_l · z_l` is `sum_{n=0..256} b_ext[l][255 + i - n] · z_l[n]`.
    b_ext: Vec<[Limbs8; DEGREE + SCALARS - 1]>,
}

impl HashedInput {
    pub fn new(key: &PublicKey, input: &[u8]) -> Self {
        let hash = key.hash.with_input(input);
        let mut stream = hash.stream(hash::INPUT, &[]);
        let mut raw = vec![0u8; RANKS[6] * DEGREE * SCALAR_BYTES];
        stream.fill(&mut raw);

        let mut b_ext = vec![[Limbs8([0u32; LIMBS]); DEGREE + SCALARS - 1]; RANKS[6]];
        for l in 0..RANKS[6] {
            let base = l * DEGREE * SCALAR_BYTES;
            for n in 0..DEGREE {
                let mut bytes = [0u8; 32];
                bytes[..SCALAR_BYTES]
                    .copy_from_slice(&raw[base + n * SCALAR_BYTES..base + (n + 1) * SCALAR_BYTES]);
                let coeff = U256::from_le_bytes(&bytes);
                if n < SCALARS {
                    let dst = &mut b_ext[l][255 + n].0;
                    for limb in 0..LIMBS {
                        dst[limb] = coeff.bits(limb as u32 * LIMB_BITS, LIMB_BITS) as u32;
                    }
                }
                if n >= 1 {
                    let neg = (U256::ZERO - coeff).truncate(VALUE_BITS);
                    let dst = &mut b_ext[l][n - 1].0;
                    for limb in 0..LIMBS {
                        dst[limb] = neg.bits(limb as u32 * LIMB_BITS, LIMB_BITS) as u32;
                    }
                }
            }
        }
        Self { hash, b_ext }
    }

    /// Dot(z), for signed or unsigned coefficients of magnitude at most p (used by `evaluate`/`prove`).
    pub fn dot(&self, z: &[Poly]) -> Value {
        let mut sums = [[0i64; LIMBS]; SCALARS];
        for l in 0..RANKS[6] {
            let bl = &self.b_ext[l];
            let zl = &z[l];
            for n in 0..DEGREE {
                let zv = zl[n] as i64;
                let idx = 255 - n;
                for i in 0..SCALARS {
                    let b_limbs = &bl[idx + i].0;
                    for limb in 0..LIMBS {
                        sums[i][limb] += zv * b_limbs[limb] as i64;
                    }
                }
            }
        }
        let mut value = [U256::ZERO; SCALARS];
        for i in 0..SCALARS {
            value[i] = join_limbs_signed(&sums[i]);
        }
        value
    }

    /// Batched `Dot(z_j)` for 8 Fan responses `z_0..z_7` whose coefficients lie in `0..=MAX_QUOTIENT`.
    /// Loads `b_ext` once for all 8 responses and uses NEON (`aarch64`) or SIMD128 (`wasm32`).
    #[allow(unsafe_code)]
    pub fn dot_batch8(&self, z_batch: &[&[Poly]; BATCH]) -> [Value; BATCH] {
        #[cfg(target_arch = "aarch64")]
        let sums = unsafe { neon_dot::dot_batch8_neon(&self.b_ext, z_batch) };
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        let sums = unsafe { wasm_simd_dot::dot_batch8_wasm_simd(&self.b_ext, z_batch) };
        #[cfg(not(any(
            target_arch = "aarch64",
            all(target_arch = "wasm32", target_feature = "simd128")
        )))]
        let sums = dot_batch8_portable(&self.b_ext, z_batch);

        let mut values = [[U256::ZERO; SCALARS]; BATCH];
        for lane in 0..BATCH {
            for i in 0..SCALARS {
                values[lane][i] = join_limbs_unsigned(&sums[lane][i]);
            }
        }
        values
    }

    /// Out(w).
    pub fn output(&self, value: &Value) -> Output {
        let mut digits = [0; SCALARS];
        for i in 0..SCALARS {
            digits[i] = scale_to_digits(value[i]).bits(0, DIGIT_BITS) as i64;
        }
        let mut packed = Vec::new();
        pack(&mut packed, &digits, DIGIT_BITS as usize);
        let mut output = [0; 32];
        self.hash.stream(hash::OUTPUT, &packed).fill(&mut output);
        Output(output)
    }
}

#[cfg(any(
    not(any(
        target_arch = "aarch64",
        all(target_arch = "wasm32", target_feature = "simd128")
    )),
    all(test, target_arch = "aarch64")
))]
fn dot_batch8_portable(
    b_ext: &[[Limbs8; DEGREE + SCALARS - 1]],
    z_batch: &[&[Poly]; BATCH],
) -> [[[u64; LIMBS]; SCALARS]; BATCH] {
    let mut sums = [[[0u64; LIMBS]; SCALARS]; BATCH];
    for l in 0..RANKS[6] {
        let bl = &b_ext[l];
        for n in 0..DEGREE {
            let idx = 255 - n;
            let zs: [u64; BATCH] = std::array::from_fn(|lane| z_batch[lane][l][n] as u64);
            for i in 0..SCALARS {
                let b_limbs = &bl[idx + i].0;
                for lane in 0..BATCH {
                    let zv = zs[lane];
                    for limb in 0..LIMBS {
                        sums[lane][i][limb] += zv * b_limbs[limb] as u64;
                    }
                }
            }
        }
    }
    sums
}

#[cfg(target_arch = "aarch64")]
#[allow(unsafe_code)]
mod neon_dot {
    use std::arch::aarch64::{
        vdupq_n_u64, vget_high_u32, vget_low_u32, vld1q_u32, vmlal_n_u32, vst1q_u64,
    };

    use super::{BATCH, DEGREE, LIMBS, Limbs8, Poly, RANKS, SCALARS};

    /// NEON batched `Dot` over 8 nonnegative Fan responses (`0 <= z <= MAX_QUOTIENT`).
    /// Processes 4 responses per register pass (`4 × 4` NEON accumulators = 16 regs, zero spills)
    /// while reusing the 4 scalar `b_ext` vectors loaded from L1D cache.
    pub(super) unsafe fn dot_batch8_neon(
        b_ext: &[[Limbs8; DEGREE + SCALARS - 1]],
        z_batch: &[&[Poly]; BATCH],
    ) -> [[[u64; LIMBS]; SCALARS]; BATCH] {
        // SAFETY: all slices have fixed sizes `RANKS[6] = 36`, `DEGREE = 256`, `LIMBS = 8`.
        unsafe {
            let mut sums = [[[0u64; LIMBS]; SCALARS]; BATCH];
            let zero = vdupq_n_u64(0);

            // Keep `l` outer so `b_ext[l]` (8.3 KB) stays pinned in L1D across both 4-lane halves
            // and all 4 scalars.
            for l in 0..RANKS[6] {
                let bl = b_ext.get_unchecked(l);
                for half in 0..2 {
                    let base_lane = half * 4;
                    let p0 = z_batch[base_lane][l].as_ptr();
                    let p1 = z_batch[base_lane + 1][l].as_ptr();
                    let p2 = z_batch[base_lane + 2][l].as_ptr();
                    let p3 = z_batch[base_lane + 3][l].as_ptr();

                    for i in 0..SCALARS {
                        let mut a00 = zero;
                        let mut a01 = zero;
                        let mut a02 = zero;
                        let mut a03 = zero;
                        let mut a10 = zero;
                        let mut a11 = zero;
                        let mut a12 = zero;
                        let mut a13 = zero;
                        let mut a20 = zero;
                        let mut a21 = zero;
                        let mut a22 = zero;
                        let mut a23 = zero;
                        let mut a30 = zero;
                        let mut a31 = zero;
                        let mut a32 = zero;
                        let mut a33 = zero;

                        for n in 0..DEGREE {
                            let bp = bl.get_unchecked(255 + i - n).0.as_ptr();
                            let b0 = vld1q_u32(bp);
                            let b1 = vld1q_u32(bp.add(4));
                            let b0_lo = vget_low_u32(b0);
                            let b0_hi = vget_high_u32(b0);
                            let b1_lo = vget_low_u32(b1);
                            let b1_hi = vget_high_u32(b1);

                            let z0 = *p0.add(n) as u32;
                            let z1 = *p1.add(n) as u32;
                            let z2 = *p2.add(n) as u32;
                            let z3 = *p3.add(n) as u32;

                            a00 = vmlal_n_u32(a00, b0_lo, z0);
                            a01 = vmlal_n_u32(a01, b0_hi, z0);
                            a02 = vmlal_n_u32(a02, b1_lo, z0);
                            a03 = vmlal_n_u32(a03, b1_hi, z0);

                            a10 = vmlal_n_u32(a10, b0_lo, z1);
                            a11 = vmlal_n_u32(a11, b0_hi, z1);
                            a12 = vmlal_n_u32(a12, b1_lo, z1);
                            a13 = vmlal_n_u32(a13, b1_hi, z1);

                            a20 = vmlal_n_u32(a20, b0_lo, z2);
                            a21 = vmlal_n_u32(a21, b0_hi, z2);
                            a22 = vmlal_n_u32(a22, b1_lo, z2);
                            a23 = vmlal_n_u32(a23, b1_hi, z2);

                            a30 = vmlal_n_u32(a30, b0_lo, z3);
                            a31 = vmlal_n_u32(a31, b0_hi, z3);
                            a32 = vmlal_n_u32(a32, b1_lo, z3);
                            a33 = vmlal_n_u32(a33, b1_hi, z3);
                        }

                        let mut tmp = [[0u64; LIMBS]; 4];
                        vst1q_u64(tmp[0].as_mut_ptr(), a00);
                        vst1q_u64(tmp[0].as_mut_ptr().add(2), a01);
                        vst1q_u64(tmp[0].as_mut_ptr().add(4), a02);
                        vst1q_u64(tmp[0].as_mut_ptr().add(6), a03);
                        vst1q_u64(tmp[1].as_mut_ptr(), a10);
                        vst1q_u64(tmp[1].as_mut_ptr().add(2), a11);
                        vst1q_u64(tmp[1].as_mut_ptr().add(4), a12);
                        vst1q_u64(tmp[1].as_mut_ptr().add(6), a13);
                        vst1q_u64(tmp[2].as_mut_ptr(), a20);
                        vst1q_u64(tmp[2].as_mut_ptr().add(2), a21);
                        vst1q_u64(tmp[2].as_mut_ptr().add(4), a22);
                        vst1q_u64(tmp[2].as_mut_ptr().add(6), a23);
                        vst1q_u64(tmp[3].as_mut_ptr(), a30);
                        vst1q_u64(tmp[3].as_mut_ptr().add(2), a31);
                        vst1q_u64(tmp[3].as_mut_ptr().add(4), a32);
                        vst1q_u64(tmp[3].as_mut_ptr().add(6), a33);

                        for k in 0..4 {
                            for limb in 0..LIMBS {
                                sums[base_lane + k][i][limb] += tmp[k][limb];
                            }
                        }
                    }
                }
            }
            sums
        }
    }
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[allow(unsafe_code)]
mod wasm_simd_dot {
    use std::arch::wasm32::{
        u32x4_splat, u64x2_add, u64x2_extmul_high_u32x4, u64x2_extmul_low_u32x4, u64x2_splat, v128,
        v128_load, v128_store,
    };

    use super::{BATCH, DEGREE, LIMBS, Limbs8, Poly, RANKS, SCALARS};

    #[repr(align(16))]
    struct AlignedTmp([[u64; LIMBS]; 4]);

    /// WebAssembly SIMD128 batched `Dot` over 8 nonnegative Fan responses (`0 <= z <= MAX_QUOTIENT`).
    /// Zero branches, zero floating-point, bit-exact identical to `dot_batch8_portable`.
    pub(super) unsafe fn dot_batch8_wasm_simd(
        b_ext: &[[Limbs8; DEGREE + SCALARS - 1]],
        z_batch: &[&[Poly]; BATCH],
    ) -> [[[u64; LIMBS]; SCALARS]; BATCH] {
        // SAFETY: all slices have fixed sizes `RANKS[6] = 36`, `DEGREE = 256`, `LIMBS = 8`, and
        // `Limbs8` / `AlignedTmp` are strictly 16-byte aligned for `v128_load` / `v128_store`.
        unsafe {
            let mut sums = [[[0u64; LIMBS]; SCALARS]; BATCH];
            let zero = u64x2_splat(0);

            for l in 0..RANKS[6] {
                let bl = b_ext.get_unchecked(l);
                for half in 0..2 {
                    let base_lane = half * 4;
                    let p0 = z_batch[base_lane][l].as_ptr();
                    let p1 = z_batch[base_lane + 1][l].as_ptr();
                    let p2 = z_batch[base_lane + 2][l].as_ptr();
                    let p3 = z_batch[base_lane + 3][l].as_ptr();

                    for i in 0..SCALARS {
                        let mut a00 = zero;
                        let mut a01 = zero;
                        let mut a02 = zero;
                        let mut a03 = zero;
                        let mut a10 = zero;
                        let mut a11 = zero;
                        let mut a12 = zero;
                        let mut a13 = zero;
                        let mut a20 = zero;
                        let mut a21 = zero;
                        let mut a22 = zero;
                        let mut a23 = zero;
                        let mut a30 = zero;
                        let mut a31 = zero;
                        let mut a32 = zero;
                        let mut a33 = zero;

                        for n in 0..DEGREE {
                            let bp = bl.get_unchecked(255 + i - n).0.as_ptr();
                            let b0 = v128_load(bp as *const v128);
                            let b1 = v128_load(bp.add(4) as *const v128);

                            let z0 = std::hint::black_box(u32x4_splat(*p0.add(n) as u32));
                            let z1 = std::hint::black_box(u32x4_splat(*p1.add(n) as u32));
                            let z2 = std::hint::black_box(u32x4_splat(*p2.add(n) as u32));
                            let z3 = std::hint::black_box(u32x4_splat(*p3.add(n) as u32));

                            a00 = u64x2_add(a00, u64x2_extmul_low_u32x4(b0, z0));
                            a01 = u64x2_add(a01, u64x2_extmul_high_u32x4(b0, z0));
                            a02 = u64x2_add(a02, u64x2_extmul_low_u32x4(b1, z0));
                            a03 = u64x2_add(a03, u64x2_extmul_high_u32x4(b1, z0));

                            a10 = u64x2_add(a10, u64x2_extmul_low_u32x4(b0, z1));
                            a11 = u64x2_add(a11, u64x2_extmul_high_u32x4(b0, z1));
                            a12 = u64x2_add(a12, u64x2_extmul_low_u32x4(b1, z1));
                            a13 = u64x2_add(a13, u64x2_extmul_high_u32x4(b1, z1));

                            a20 = u64x2_add(a20, u64x2_extmul_low_u32x4(b0, z2));
                            a21 = u64x2_add(a21, u64x2_extmul_high_u32x4(b0, z2));
                            a22 = u64x2_add(a22, u64x2_extmul_low_u32x4(b1, z2));
                            a23 = u64x2_add(a23, u64x2_extmul_high_u32x4(b1, z2));

                            a30 = u64x2_add(a30, u64x2_extmul_low_u32x4(b0, z3));
                            a31 = u64x2_add(a31, u64x2_extmul_high_u32x4(b0, z3));
                            a32 = u64x2_add(a32, u64x2_extmul_low_u32x4(b1, z3));
                            a33 = u64x2_add(a33, u64x2_extmul_high_u32x4(b1, z3));
                        }

                        let mut tmp = AlignedTmp([[0u64; LIMBS]; 4]);
                        v128_store(tmp.0[0].as_mut_ptr() as *mut v128, a00);
                        v128_store(tmp.0[0].as_mut_ptr().add(2) as *mut v128, a01);
                        v128_store(tmp.0[0].as_mut_ptr().add(4) as *mut v128, a02);
                        v128_store(tmp.0[0].as_mut_ptr().add(6) as *mut v128, a03);
                        v128_store(tmp.0[1].as_mut_ptr() as *mut v128, a10);
                        v128_store(tmp.0[1].as_mut_ptr().add(2) as *mut v128, a11);
                        v128_store(tmp.0[1].as_mut_ptr().add(4) as *mut v128, a12);
                        v128_store(tmp.0[1].as_mut_ptr().add(6) as *mut v128, a13);
                        v128_store(tmp.0[2].as_mut_ptr() as *mut v128, a20);
                        v128_store(tmp.0[2].as_mut_ptr().add(2) as *mut v128, a21);
                        v128_store(tmp.0[2].as_mut_ptr().add(4) as *mut v128, a22);
                        v128_store(tmp.0[2].as_mut_ptr().add(6) as *mut v128, a23);
                        v128_store(tmp.0[3].as_mut_ptr() as *mut v128, a30);
                        v128_store(tmp.0[3].as_mut_ptr().add(2) as *mut v128, a31);
                        v128_store(tmp.0[3].as_mut_ptr().add(4) as *mut v128, a32);
                        v128_store(tmp.0[3].as_mut_ptr().add(6) as *mut v128, a33);

                        for k in 0..4 {
                            for limb in 0..LIMBS {
                                sums[base_lane + k][i][limb] += tmp.0[k][limb];
                            }
                        }
                    }
                }
            }
            sums
        }
    }
}

/// ⌊2^β·J·w/Q⌋, with no reduction modulo Q. Its low β bits are the scalar's digits.
pub(crate) fn scale_to_digits(w: U256) -> U256 {
    (w * U256::from(COFACTOR)) >> (VALUE_BITS - DIGIT_BITS)
}

fn join_limbs_signed(sums: &[i64; LIMBS]) -> U256 {
    let mut total = U256::ZERO;
    for limb in 0..LIMBS {
        total = (total << LIMB_BITS) + U256::from(sums[LIMBS - 1 - limb]);
    }
    total.truncate(VALUE_BITS)
}

fn join_limbs_unsigned(sums: &[u64; LIMBS]) -> U256 {
    let mut total = U256::ZERO;
    for limb in 0..LIMBS {
        total = (total << LIMB_BITS) + U256::from(sums[LIMBS - 1 - limb]);
    }
    total.truncate(VALUE_BITS)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::SecretKey;

    #[test]
    fn dot_batch8_matches_single_dot() {
        let sk = SecretKey::from_seed(&[3; 32]);
        let input = HashedInput::new(sk.public_key(), b"dot-batch-test");
        let polys: [Vec<Poly>; BATCH] = std::array::from_fn(|lane| {
            (0..RANKS[6])
                .map(|l| {
                    std::array::from_fn(|n| {
                        (((lane * 131 + l * 17 + n * 7) as i32) * 12345)
                            .rem_euclid(MAX_QUOTIENT + 1)
                    })
                })
                .collect()
        });
        let refs: [&[Poly]; BATCH] = std::array::from_fn(|lane| polys[lane].as_slice());
        let batched = input.dot_batch8(&refs);
        for lane in 0..BATCH {
            assert_eq!(batched[lane], input.dot(&polys[lane]));
        }
        #[cfg(target_arch = "aarch64")]
        {
            let portable = dot_batch8_portable(&input.b_ext, &refs);
            #[allow(unsafe_code)]
            let neon = unsafe { neon_dot::dot_batch8_neon(&input.b_ext, &refs) };
            assert_eq!(portable, neon);
        }
    }
}
