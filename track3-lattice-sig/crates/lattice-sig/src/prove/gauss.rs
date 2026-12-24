//! Gauss(ν), the discrete Gaussian sampler (SPEC.md §7).
//!
//! Every draw scans the full CDF tail table in constant time (zero secret-dependent branches).
//! On AArch64 NEON, processes 16 draws in parallel using 4-lane `uint32x4_t` borrow-chained
//! comparisons partitioned by public compile-time zero-limb boundaries (4/3/2/1 active 32-bit
//! limbs), with a bit-exact portable fallback.

use crate::ct::Choice;
#[cfg(test)]
use crate::hash::Stream;

/// The next 16 bytes, as a little-endian `u128`.
#[cfg(test)]
#[inline]
pub fn coin(coins: &mut Stream) -> u128 {
    let mut bytes = [0; 16];
    coins.fill(&mut bytes);
    u128::from_le_bytes(bytes)
}

/// Converts 16 little-endian bytes to `u128`.
#[inline(always)]
pub fn coin_from_bytes(bytes: &[u8]) -> u128 {
    let mut b = [0u8; 16];
    b.copy_from_slice(&bytes[..16]);
    u128::from_le_bytes(b)
}

/// A single draw from the distribution whose nonzero θᵢ are `tails`.
#[cfg(test)]
pub fn sample(tails: &[u128], coins: &mut Stream) -> i32 {
    let u = coin(coins);
    sample_one(tails, u)
}

#[cfg(test)]
#[inline(always)]
fn sample_one(tails: &[u128], u: u128) -> i32 {
    let half = u >> 1;
    let mut size = 0i64;
    for &t in tails {
        size += (half.wrapping_sub(t) >> 127) as i64;
    }
    Choice::odd(u as u64).select(-size, size) as i32
}

/// Pre-split 32-bit limb tail table with public compile-time thresholds where upper limbs become 0.
pub struct SplitTails<const N: usize> {
    pub w0: [u32; N],
    pub w1: [u32; N],
    pub w2: [u32; N],
    pub w3: [u32; N],
    /// First index where `w3 == 0` (active limbs drop from 4 to 3).
    #[cfg_attr(
        not(any(
            target_arch = "aarch64",
            all(target_arch = "wasm32", target_feature = "simd128")
        )),
        allow(dead_code)
    )]
    pub z3: usize,
    /// First index where `w2 == 0 && w3 == 0` (active limbs drop from 3 to 2).
    pub z2: usize,
    /// First index where `w1 == 0 && w2 == 0 && w3 == 0` (active limbs drop from 2 to 1).
    #[cfg_attr(
        not(any(
            target_arch = "aarch64",
            all(target_arch = "wasm32", target_feature = "simd128")
        )),
        allow(dead_code)
    )]
    pub z1: usize,
}

impl<const N: usize> SplitTails<N> {
    pub const fn new(tails: &[u128; N]) -> Self {
        let mut w0 = [0u32; N];
        let mut w1 = [0u32; N];
        let mut w2 = [0u32; N];
        let mut w3 = [0u32; N];
        let mut z3 = N;
        let mut z2 = N;
        let mut z1 = N;
        let mut i = 0;
        while i < N {
            let t = tails[i];
            w0[i] = t as u32;
            w1[i] = (t >> 32) as u32;
            w2[i] = (t >> 64) as u32;
            w3[i] = (t >> 96) as u32;
            // Borrow-chaining `t_k - (-1) = t_k + 1` requires `w1, w2, w3 < u32::MAX`.
            assert!(w1[i] < u32::MAX && w2[i] < u32::MAX && w3[i] < u32::MAX);
            if w3[i] == 0 && z3 == N {
                z3 = i;
            }
            if w3[i] == 0 && w2[i] == 0 && z2 == N {
                z2 = i;
            }
            if w3[i] == 0 && w2[i] == 0 && w1[i] == 0 && z1 == N {
                z1 = i;
            }
            i += 1;
        }
        // Assert monotonic zero-limb regions so the tiered scan is unconditionally exact.
        let mut j = z3;
        while j < N {
            assert!(w3[j] == 0);
            j += 1;
        }
        let mut j = z2;
        while j < N {
            assert!(w2[j] == 0 && w3[j] == 0);
            j += 1;
        }
        let mut j = z1;
        while j < N {
            assert!(w1[j] == 0 && w2[j] == 0 && w3[j] == 0);
            j += 1;
        }
        Self {
            w0,
            w1,
            w2,
            w3,
            z3,
            z2,
            z1,
        }
    }
}

/// Samples `out.len()` draws from `tails` using raw `16 * out.len()` bytes of `coin_bytes`, in
/// constant time.
#[allow(unsafe_code)]
pub fn sample_slice<const N: usize>(tails: &SplitTails<N>, coin_bytes: &[u8], out: &mut [i32]) {
    debug_assert_eq!(coin_bytes.len(), out.len() * 16);

    #[cfg(target_arch = "aarch64")]
    {
        let chunks = out.len() / 16;
        if chunks > 0 {
            // SAFETY: `coin_bytes` has at least `chunks * 256` bytes and `out` has `chunks * 16`.
            unsafe {
                neon_gauss::sample_chunks16(
                    tails,
                    &coin_bytes[..chunks * 256],
                    &mut out[..chunks * 16],
                );
            }
        }
        let done = chunks * 16;
        for idx in done..out.len() {
            let u = coin_from_bytes(&coin_bytes[16 * idx..16 * idx + 16]);
            out[idx] = sample_one_split(tails, u);
        }
    }

    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        let chunks = out.len() / 16;
        if chunks > 0 {
            // SAFETY: `coin_bytes` has at least `chunks * 256` bytes and `out` has `chunks * 16`.
            unsafe {
                wasm_simd_gauss::sample_chunks16(
                    tails,
                    &coin_bytes[..chunks * 256],
                    &mut out[..chunks * 16],
                );
            }
        }
        let done = chunks * 16;
        for idx in done..out.len() {
            let u = coin_from_bytes(&coin_bytes[16 * idx..16 * idx + 16]);
            out[idx] = sample_one_split(tails, u);
        }
    }

    #[cfg(not(any(
        target_arch = "aarch64",
        all(target_arch = "wasm32", target_feature = "simd128")
    )))]
    {
        sample_slice_portable(tails, coin_bytes, out);
    }
}

#[inline(always)]
fn sample_one_split<const N: usize>(tails: &SplitTails<N>, u: u128) -> i32 {
    let half = u >> 1;
    let mut size = 0i64;
    for i in 0..N {
        let t = (tails.w0[i] as u128)
            | ((tails.w1[i] as u128) << 32)
            | ((tails.w2[i] as u128) << 64)
            | ((tails.w3[i] as u128) << 96);
        size += (half.wrapping_sub(t) >> 127) as i64;
    }
    Choice::odd(u as u64).select(-size, size) as i32
}

#[cfg(any(
    not(any(
        target_arch = "aarch64",
        all(target_arch = "wasm32", target_feature = "simd128")
    )),
    test
))]
fn sample_slice_portable<const N: usize>(
    tails: &SplitTails<N>,
    coin_bytes: &[u8],
    out: &mut [i32],
) {
    let mut idx = 0;
    while idx + 8 <= out.len() {
        let mut x_lo = [0u64; 8];
        let mut x_hi = [0u64; 8];
        let mut sign_odd = [0u64; 8];
        for l in 0..8 {
            let u = coin_from_bytes(&coin_bytes[16 * (idx + l)..16 * (idx + l) + 16]);
            let half = u >> 1;
            x_lo[l] = half as u64;
            x_hi[l] = (half >> 64) as u64;
            sign_odd[l] = u as u64;
        }
        let mut cnt = [0i64; 8];
        for i in 0..tails.z2 {
            let tl = (tails.w0[i] as u64) | ((tails.w1[i] as u64) << 32);
            let th = (tails.w2[i] as u64) | ((tails.w3[i] as u64) << 32);
            for l in 0..8 {
                let borrow = std::hint::black_box(u64::from(x_lo[l] < tl));
                cnt[l] += std::hint::black_box(i64::from(x_hi[l] < th + borrow));
            }
        }
        // Hoist `x_hi[l] == 0` out of the lower-limb tail loop as a branchless 0/1 mask, and guard
        // both operands with `black_box` so LLVM's X86CmovConverter cannot lower `&` into a `jbe`
        // branch on secret `x_lo[l]`.
        let x_hi_zero: [i64; 8] = std::array::from_fn(|l| {
            std::hint::black_box((((x_hi[l] | x_hi[l].wrapping_neg()) >> 63) ^ 1) as i64)
        });
        for i in tails.z2..N {
            let tl = (tails.w0[i] as u64) | ((tails.w1[i] as u64) << 32);
            for l in 0..8 {
                let lt = std::hint::black_box(i64::from(x_lo[l] < tl));
                cnt[l] += x_hi_zero[l] & lt;
            }
        }
        for l in 0..8 {
            out[idx + l] = Choice::odd(sign_odd[l]).select(-cnt[l], cnt[l]) as i32;
        }
        idx += 8;
    }
    while idx < out.len() {
        let u = coin_from_bytes(&coin_bytes[16 * idx..16 * idx + 16]);
        out[idx] = sample_one_split(tails, u);
        idx += 1;
    }
}

#[cfg(target_arch = "aarch64")]
#[allow(unsafe_code)]
mod neon_gauss {
    use std::arch::aarch64::{
        uint32x4_t, vandq_u32, vceqq_u32, vcltq_u32, vdupq_n_u32, vld1q_u32, vst1q_u32, vsubq_u32,
    };

    use super::{SplitTails, coin_from_bytes};
    use crate::ct::Choice;

    /// Constant-time 16-draw NEON `uint32x4_t` scan (4 vectors × 4 lanes = 16 draws).
    /// Uses borrow-chaining across 4/3/2/1 active 32-bit limbs for the 4 compile-time table tiers.
    pub(super) unsafe fn sample_chunks16<const N: usize>(
        tails: &SplitTails<N>,
        coin_bytes: &[u8],
        out: &mut [i32],
    ) {
        // SAFETY: caller guarantees `out.len() % 16 == 0` and `coin_bytes.len() == out.len() * 16`.
        unsafe {
            let zero = vdupq_n_u32(0);
            let mut idx = 0;
            while idx < out.len() {
                let mut x0 = [0u32; 16];
                let mut x1 = [0u32; 16];
                let mut x2 = [0u32; 16];
                let mut x3 = [0u32; 16];
                let mut odd = [0u64; 16];
                for l in 0..16 {
                    let u = coin_from_bytes(&coin_bytes[16 * (idx + l)..16 * (idx + l) + 16]);
                    let half = u >> 1;
                    x0[l] = half as u32;
                    x1[l] = (half >> 32) as u32;
                    x2[l] = (half >> 64) as u32;
                    x3[l] = (half >> 96) as u32;
                    odd[l] = u as u64;
                }

                let mut c = [zero; 4];
                let mut vx0 = [zero; 4];
                let mut vx1 = [zero; 4];
                let mut vx2 = [zero; 4];
                let mut vx3 = [zero; 4];
                for g in 0..4 {
                    vx0[g] = vld1q_u32(x0.as_ptr().add(4 * g));
                    vx1[g] = vld1q_u32(x1.as_ptr().add(4 * g));
                    vx2[g] = vld1q_u32(x2.as_ptr().add(4 * g));
                    vx3[g] = vld1q_u32(x3.as_ptr().add(4 * g));
                }

                // Tier 1: 4 active limbs (0..z3)
                for i in 0..tails.z3 {
                    let t0 = vdupq_n_u32(*tails.w0.get_unchecked(i));
                    let t1 = vdupq_n_u32(*tails.w1.get_unchecked(i));
                    let t2 = vdupq_n_u32(*tails.w2.get_unchecked(i));
                    let t3 = vdupq_n_u32(*tails.w3.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = vcltq_u32(vx0[g], t0);
                        let b1 = vcltq_u32(vx1[g], vsubq_u32(t1, b0));
                        let b2 = vcltq_u32(vx2[g], vsubq_u32(t2, b1));
                        let b3 = vcltq_u32(vx3[g], vsubq_u32(t3, b2));
                        c[g] = vsubq_u32(c[g], b3);
                    }
                }

                // Tier 2: 3 active limbs (z3..z2), x3 must be 0
                let z3_mask: [uint32x4_t; 4] = std::array::from_fn(|g| vceqq_u32(vx3[g], zero));
                for i in tails.z3..tails.z2 {
                    let t0 = vdupq_n_u32(*tails.w0.get_unchecked(i));
                    let t1 = vdupq_n_u32(*tails.w1.get_unchecked(i));
                    let t2 = vdupq_n_u32(*tails.w2.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = vcltq_u32(vx0[g], t0);
                        let b1 = vcltq_u32(vx1[g], vsubq_u32(t1, b0));
                        let b2 = vcltq_u32(vx2[g], vsubq_u32(t2, b1));
                        c[g] = vsubq_u32(c[g], vandq_u32(b2, z3_mask[g]));
                    }
                }

                // Tier 3: 2 active limbs (z2..z1), x2 == 0 && x3 == 0
                let z2_mask: [uint32x4_t; 4] =
                    std::array::from_fn(|g| vandq_u32(z3_mask[g], vceqq_u32(vx2[g], zero)));
                for i in tails.z2..tails.z1 {
                    let t0 = vdupq_n_u32(*tails.w0.get_unchecked(i));
                    let t1 = vdupq_n_u32(*tails.w1.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = vcltq_u32(vx0[g], t0);
                        let b1 = vcltq_u32(vx1[g], vsubq_u32(t1, b0));
                        c[g] = vsubq_u32(c[g], vandq_u32(b1, z2_mask[g]));
                    }
                }

                // Tier 4: 1 active limb (z1..N), x1 == 0 && x2 == 0 && x3 == 0
                let z1_mask: [uint32x4_t; 4] =
                    std::array::from_fn(|g| vandq_u32(z2_mask[g], vceqq_u32(vx1[g], zero)));
                for i in tails.z1..N {
                    let t0 = vdupq_n_u32(*tails.w0.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = vcltq_u32(vx0[g], t0);
                        c[g] = vsubq_u32(c[g], vandq_u32(b0, z1_mask[g]));
                    }
                }

                let mut counts = [0u32; 16];
                for g in 0..4 {
                    vst1q_u32(counts.as_mut_ptr().add(4 * g), c[g]);
                }
                for l in 0..16 {
                    let size = counts[l] as i64;
                    out[idx + l] = Choice::odd(odd[l]).select(-size, size) as i32;
                }
                idx += 16;
            }
        }
    }
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[allow(unsafe_code)]
mod wasm_simd_gauss {
    use std::arch::wasm32::{
        u32x4_eq, u32x4_lt, u32x4_splat, u32x4_sub, v128, v128_and, v128_load, v128_store,
    };

    use super::{SplitTails, coin_from_bytes};
    use crate::ct::Choice;

    #[repr(align(16))]
    struct Aligned16([u32; 16]);

    /// Constant-time 16-draw WebAssembly SIMD128 `u32x4` scan (4 vectors × 4 lanes = 16 draws).
    /// Bit-exact mirror of `neon_gauss::sample_chunks16`: zero floating-point, zero secret
    /// branches, full 4-tier CDF tail scan.
    pub(super) unsafe fn sample_chunks16<const N: usize>(
        tails: &SplitTails<N>,
        coin_bytes: &[u8],
        out: &mut [i32],
    ) {
        // SAFETY: caller guarantees `out.len() % 16 == 0` and `coin_bytes.len() == out.len() * 16`.
        // All `Aligned16` buffers are 16-byte aligned for `v128_load` / `v128_store`.
        unsafe {
            let zero = u32x4_splat(0);
            let mut idx = 0;
            while idx < out.len() {
                let mut x0 = Aligned16([0u32; 16]);
                let mut x1 = Aligned16([0u32; 16]);
                let mut x2 = Aligned16([0u32; 16]);
                let mut x3 = Aligned16([0u32; 16]);
                let mut odd = [0u64; 16];
                for l in 0..16 {
                    let u = coin_from_bytes(&coin_bytes[16 * (idx + l)..16 * (idx + l) + 16]);
                    let half = u >> 1;
                    x0.0[l] = half as u32;
                    x1.0[l] = (half >> 32) as u32;
                    x2.0[l] = (half >> 64) as u32;
                    x3.0[l] = (half >> 96) as u32;
                    odd[l] = u as u64;
                }

                let mut c = [zero; 4];
                let mut vx0 = [zero; 4];
                let mut vx1 = [zero; 4];
                let mut vx2 = [zero; 4];
                let mut vx3 = [zero; 4];
                for g in 0..4 {
                    vx0[g] = v128_load(x0.0.as_ptr().add(4 * g) as *const v128);
                    vx1[g] = v128_load(x1.0.as_ptr().add(4 * g) as *const v128);
                    vx2[g] = v128_load(x2.0.as_ptr().add(4 * g) as *const v128);
                    vx3[g] = v128_load(x3.0.as_ptr().add(4 * g) as *const v128);
                }

                // Tier 1: 4 active limbs (0..z3)
                for i in 0..tails.z3 {
                    let t0 = u32x4_splat(*tails.w0.get_unchecked(i));
                    let t1 = u32x4_splat(*tails.w1.get_unchecked(i));
                    let t2 = u32x4_splat(*tails.w2.get_unchecked(i));
                    let t3 = u32x4_splat(*tails.w3.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = u32x4_lt(vx0[g], t0);
                        let b1 = u32x4_lt(vx1[g], u32x4_sub(t1, b0));
                        let b2 = u32x4_lt(vx2[g], u32x4_sub(t2, b1));
                        let b3 = u32x4_lt(vx3[g], u32x4_sub(t3, b2));
                        c[g] = u32x4_sub(c[g], b3);
                    }
                }

                // Tier 2: 3 active limbs (z3..z2), x3 must be 0
                let z3_mask: [v128; 4] = std::array::from_fn(|g| u32x4_eq(vx3[g], zero));
                for i in tails.z3..tails.z2 {
                    let t0 = u32x4_splat(*tails.w0.get_unchecked(i));
                    let t1 = u32x4_splat(*tails.w1.get_unchecked(i));
                    let t2 = u32x4_splat(*tails.w2.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = u32x4_lt(vx0[g], t0);
                        let b1 = u32x4_lt(vx1[g], u32x4_sub(t1, b0));
                        let b2 = u32x4_lt(vx2[g], u32x4_sub(t2, b1));
                        c[g] = u32x4_sub(c[g], v128_and(b2, z3_mask[g]));
                    }
                }

                // Tier 3: 2 active limbs (z2..z1), x2 == 0 && x3 == 0
                let z2_mask: [v128; 4] =
                    std::array::from_fn(|g| v128_and(z3_mask[g], u32x4_eq(vx2[g], zero)));
                for i in tails.z2..tails.z1 {
                    let t0 = u32x4_splat(*tails.w0.get_unchecked(i));
                    let t1 = u32x4_splat(*tails.w1.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = u32x4_lt(vx0[g], t0);
                        let b1 = u32x4_lt(vx1[g], u32x4_sub(t1, b0));
                        c[g] = u32x4_sub(c[g], v128_and(b1, z2_mask[g]));
                    }
                }

                // Tier 4: 1 active limb (z1..N), x1 == 0 && x2 == 0 && x3 == 0
                let z1_mask: [v128; 4] =
                    std::array::from_fn(|g| v128_and(z2_mask[g], u32x4_eq(vx1[g], zero)));
                for i in tails.z1..N {
                    let t0 = u32x4_splat(*tails.w0.get_unchecked(i));
                    for g in 0..4 {
                        let b0 = u32x4_lt(vx0[g], t0);
                        c[g] = u32x4_sub(c[g], v128_and(b0, z1_mask[g]));
                    }
                }

                let mut counts = Aligned16([0u32; 16]);
                for g in 0..4 {
                    v128_store(counts.0.as_mut_ptr().add(4 * g) as *mut v128, c[g]);
                }
                for l in 0..16 {
                    let size = counts.0[l] as i64;
                    out[idx + l] = Choice::odd(odd[l]).select(-size, size) as i32;
                }
                idx += 16;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;
    use crate::tables::Z_TAILS;

    /// Real coins hardly ever come near a threshold, so the thresholds are put around the coin.
    #[test]
    fn every_threshold_counts_and_the_comparison_is_strict() {
        for tag in 0..8 {
            let u = coin(&mut xof(tag, &[]));
            let sign = if u.is_multiple_of(2) { 1 } else { -1 };
            for above in 0..=Z_TAILS.len() {
                let mut tails = [u / 2; Z_TAILS.len()];
                tails[..above].fill(u / 2 + 1);
                assert_eq!(sample(&tails, &mut xof(tag, &[])), sign * above as i32);
            }
        }
    }

    #[test]
    fn batched_sampler_matches_scalar_on_boundary_and_random_coins() {
        let split = SplitTails::new(&Z_TAILS);
        let mut coin_bytes = vec![0u8; 256 * 16];
        xof(7, b"gauss-batch").fill(&mut coin_bytes);
        let edge_us: [u128; 12] = [
            0,
            1,
            u128::MAX,
            u128::MAX - 1,
            (Z_TAILS[0] << 1),
            (Z_TAILS[0] << 1) - 1,
            (Z_TAILS[split.z3] << 1),
            (Z_TAILS[split.z3] << 1) - 1,
            (Z_TAILS[split.z2] << 1),
            (Z_TAILS[split.z2] << 1) - 1,
            (Z_TAILS[split.z1] << 1),
            (Z_TAILS[split.z1] << 1) - 1,
        ];
        for (i, &u) in edge_us.iter().enumerate() {
            coin_bytes[16 * i..16 * i + 16].copy_from_slice(&u.to_le_bytes());
        }

        let mut batched = vec![0i32; 256];
        sample_slice(&split, &coin_bytes, &mut batched);

        let mut portable = vec![0i32; 256];
        sample_slice_portable(&split, &coin_bytes, &mut portable);

        for i in 0..256 {
            let u = coin_from_bytes(&coin_bytes[16 * i..16 * i + 16]);
            let scalar = sample_one(&Z_TAILS, u);
            assert_eq!(batched[i], scalar, "mismatch at index {i}");
            assert_eq!(portable[i], scalar, "portable mismatch at index {i}");
        }
    }
}
