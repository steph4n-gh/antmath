//! In-place 2-pass radix-16 negacyclic NTT modulo q = 2⁴⁸ − 5·2²⁷ + 1 (pure-integer 64-bit Shoup)
//! paired with 8-way batched 27-bit split Montgomery inner products (AArch64 NEON `vmlal_n_u32`
//! with bit-exact portable fallback).
//!
//! All loops iterate over fixed public bounds with zero secret-dependent branches or addresses.

use super::field::{Constant, Fq, SplitWord, redc_27};
use super::{DEGREE, Poly, Residues};
use crate::params::PRIME;

/// Batch width for simultaneous response expansion.
pub const BATCH: usize = 8;

/// Four consecutive rows × eight contiguous response polynomials (`[row][lane][coeff]`).
pub type Rows4Batch8 = [[Residues; BATCH]; 4];

const fn power(base: i64, mut exponent: i64) -> i64 {
    let mut result = 1i128;
    let mut square = base as i128;
    while exponent > 0 {
        if exponent % 2 == 1 {
            result = result * square % PRIME as i128;
        }
        square = square * square % PRIME as i128;
        exponent /= 2;
    }
    result as i64
}

/// A primitive 512th root of unity modulo q, its inverse, and 256⁻¹ mod q.
const ROOT: i64 = 111_395_257_068_977;
const INVERSE_ROOT: i64 = 58_431_343_920_990;
const INVERSE_DEGREE: i64 = 280_374_796_615_681;

/// Pre-scaling factor `2⁵⁴ · 256⁻¹ mod q` baked into transformed matrix entries so that
/// `redc_27(sum(A · z))` automatically divides by both `2⁵⁴` and `256`.
const MONT_SCALE: i64 =
    (((1i128 << 54) % PRIME as i128) * INVERSE_DEGREE as i128 % PRIME as i128) as i64;

const _: () = assert!(power(ROOT, DEGREE as i64) == PRIME - 1);
const _: () = assert!(power(ROOT, 2 * DEGREE as i64 - 1) == INVERSE_ROOT);
const _: () = assert!(power(DEGREE as i64, PRIME - 2) == INVERSE_DEGREE);

/// Bit-reversed twiddles indexed by factor `1..256` (entry 0 is unused).
static FORWARD: [Constant; DEGREE] = build_twiddles(ROOT);
static INVERSE: [Constant; DEGREE] = build_twiddles(INVERSE_ROOT);

const fn build_twiddles(root: i64) -> [Constant; DEGREE] {
    let mut table = [Constant::new(0); DEGREE];
    let mut k = 1;
    while k < DEGREE {
        table[k] = Constant::new(power(root, (k as u8).reverse_bits() as i64));
        k += 1;
    }
    table
}

/// 4-stage forward radix-16 butterfly block on 16 elements in GP registers.
#[inline(always)]
fn fwd_block16(x: &mut [Fq; 16], base0: usize) {
    let w = FORWARD[base0];
    for i in 0..8 {
        let u = x[i];
        let v = x[i + 8] * w;
        x[i] = u + v;
        x[i + 8] = u - v;
    }
    let b1 = base0 << 1;
    for g in 0..2 {
        let w = FORWARD[b1 + g];
        let o = 8 * g;
        for i in 0..4 {
            let u = x[o + i];
            let v = x[o + i + 4] * w;
            x[o + i] = u + v;
            x[o + i + 4] = u - v;
        }
    }
    let b2 = base0 << 2;
    for g in 0..4 {
        let w = FORWARD[b2 + g];
        let o = 4 * g;
        for i in 0..2 {
            let u = x[o + i];
            let v = x[o + i + 2] * w;
            x[o + i] = u + v;
            x[o + i + 2] = u - v;
        }
    }
    let b3 = base0 << 3;
    for g in 0..8 {
        let w = FORWARD[b3 + g];
        let o = 2 * g;
        let u = x[o];
        let v = x[o + 1] * w;
        x[o] = u + v;
        x[o + 1] = u - v;
    }
}

/// 4-stage inverse Gentleman-Sande radix-16 butterfly block on 16 elements in GP registers.
#[inline(always)]
fn inv_block16(x: &mut [Fq; 16], base0: usize) {
    let b3 = base0 << 3;
    for g in 0..8 {
        let w = INVERSE[b3 + g];
        let o = 2 * g;
        let u = x[o];
        let v = x[o + 1];
        x[o] = u + v;
        x[o + 1] = (u - v) * w;
    }
    let b2 = base0 << 2;
    for g in 0..4 {
        let w = INVERSE[b2 + g];
        let o = 4 * g;
        for i in 0..2 {
            let u = x[o + i];
            let v = x[o + i + 2];
            x[o + i] = u + v;
            x[o + i + 2] = (u - v) * w;
        }
    }
    let b1 = base0 << 1;
    for g in 0..2 {
        let w = INVERSE[b1 + g];
        let o = 8 * g;
        for i in 0..4 {
            let u = x[o + i];
            let v = x[o + i + 4];
            x[o + i] = u + v;
            x[o + i + 4] = (u - v) * w;
        }
    }
    let w = INVERSE[base0];
    for i in 0..8 {
        let u = x[i];
        let v = x[i + 8];
        x[i] = u + v;
        x[i + 8] = (u - v) * w;
    }
}

/// In-place forward negacyclic NTT of a single polynomial (16-element register-blocked radix-16).
#[inline]
pub fn forward(a: &mut [Fq; DEGREE]) {
    for offset in 0..16 {
        let mut x = [Fq::ZERO; 16];
        for m in 0..16 {
            x[m] = a[16 * m + offset];
        }
        fwd_block16(&mut x, 1);
        for m in 0..16 {
            a[16 * m + offset] = x[m];
        }
    }
    for blk in 0..16 {
        let start = 16 * blk;
        let mut x = [Fq::ZERO; 16];
        x.copy_from_slice(&a[start..start + 16]);
        fwd_block16(&mut x, 16 + blk);
        a[start..start + 16].copy_from_slice(&x);
    }
}

/// Forward NTT directly from `&Poly` (`[i32; 256]`) into canonical `[0, q)` `Fq` values.
#[inline]
fn forward_from_poly(poly: &Poly) -> [Fq; DEGREE] {
    let mut a = [Fq::ZERO; DEGREE];
    for offset in 0..16 {
        let mut x = [Fq::ZERO; 16];
        for m in 0..16 {
            x[m] = Fq::new(poly[16 * m + offset] as i64);
        }
        fwd_block16(&mut x, 1);
        for m in 0..16 {
            a[16 * m + offset] = x[m];
        }
    }
    for blk in 0..16 {
        let start = 16 * blk;
        let mut x = [Fq::ZERO; 16];
        x.copy_from_slice(&a[start..start + 16]);
        fwd_block16(&mut x, 16 + blk);
        for m in 0..16 {
            a[start + m] = Fq::new(x[m].canonical());
        }
    }
    a
}

/// In-place inverse negacyclic NTT directly on `a: &mut Residues`, leaving canonical `[0, q)` values.
#[inline]
pub fn inverse_inplace_canonical(a: &mut Residues) {
    for blk in 0..16 {
        let start = 16 * blk;
        let mut x = [Fq::ZERO; 16];
        for m in 0..16 {
            x[m] = Fq::new(a[start + m]);
        }
        inv_block16(&mut x, 16 + blk);
        for m in 0..16 {
            a[start + m] = x[m].0;
        }
    }
    for offset in 0..16 {
        let mut x = [Fq::ZERO; 16];
        for m in 0..16 {
            x[m] = Fq::new(a[16 * m + offset]);
        }
        inv_block16(&mut x, 1);
        for m in 0..16 {
            a[16 * m + offset] = x[m].canonical();
        }
    }
}

/// Transforms one public matrix row (of `columns` polynomials), pre-scaled by `2⁵⁴ · 256⁻¹ mod q`,
/// and stores entries in `[root][col]` order as 27-bit split words.
pub fn transform_row(row: &[Residues]) -> Vec<SplitWord> {
    const SCALE: Constant = Constant::new(MONT_SCALE);
    let cols = row.len();
    let mut out = vec![SplitWord::default(); DEGREE * cols];
    for c in 0..cols {
        let mut values = [Fq::ZERO; DEGREE];
        for n in 0..DEGREE {
            values[n] = Fq::new(row[c][n]) * SCALE;
        }
        forward(&mut values);
        for n in 0..DEGREE {
            out[n * cols + c] = SplitWord::from_canonical(values[n].canonical());
        }
    }
    out
}

/// Transforms a single vector of small polynomials into `[root][col]` 27-bit split words.
pub fn transform_vector(vector: &[Poly]) -> Vec<SplitWord> {
    let cols = vector.len();
    let mut out = vec![SplitWord::default(); DEGREE * cols];
    for c in 0..cols {
        let values = forward_from_poly(&vector[c]);
        for n in 0..DEGREE {
            out[n * cols + c] = SplitWord::from_canonical(values[n].0);
        }
    }
    out
}

/// Inner product of one transformed matrix row with one transformed vector.
pub fn inner_product_single(row: &[SplitWord], vector: &[SplitWord], cols: usize) -> Residues {
    let mut values = [0i64; DEGREE];
    for n in 0..DEGREE {
        let a = &row[n * cols..(n + 1) * cols];
        let z = &vector[n * cols..(n + 1) * cols];
        let (mut lo, mut mid, mut hi) = (0u64, 0u64, 0u64);
        for c in 0..cols {
            let al = a[c].lo as u64;
            let ah = a[c].hi as u64;
            let zl = z[c].lo as u64;
            let zh = z[c].hi as u64;
            lo += zl * al;
            mid += zl * ah + zh * al;
            hi += zh * ah;
        }
        values[n] = redc_27(lo, mid, hi);
    }
    inverse_inplace_canonical(&mut values);
    values
}

/// Sum of two inner products `t·c + A·z` for a single response.
pub fn sum_of_inner_products_single(
    t_row: &[SplitWord],
    c_vec: &[SplitWord],
    a_row: &[SplitWord],
    z_vec: &[SplitWord],
    cols: usize,
) -> Residues {
    let mut values = [0i64; DEGREE];
    for n in 0..DEGREE {
        let tl = t_row[n].lo as u64;
        let th = t_row[n].hi as u64;
        let cl = c_vec[n].lo as u64;
        let ch = c_vec[n].hi as u64;
        let mut lo = cl * tl;
        let mut mid = cl * th + ch * tl;
        let mut hi = ch * th;

        let a = &a_row[n * cols..(n + 1) * cols];
        let z = &z_vec[n * cols..(n + 1) * cols];
        for c in 0..cols {
            let al = a[c].lo as u64;
            let ah = a[c].hi as u64;
            let zl = z[c].lo as u64;
            let zh = z[c].hi as u64;
            lo += zl * al;
            mid += zl * ah + zh * al;
            hi += zh * ah;
        }
        values[n] = redc_27(lo, mid, hi);
    }
    inverse_inplace_canonical(&mut values);
    values
}

/// Eight canonical residues (one per response in a batch of 8) split at bit 27, aligned to a
/// 64-byte cache line (`lo[8]` + `hi[8]` = 64 bytes).
#[derive(Clone, Copy, Default)]
#[repr(align(64))]
pub struct Split8 {
    pub lo: [u32; BATCH],
    pub hi: [u32; BATCH],
}

/// A reusable buffer holding 8 transformed `(c, z)` vectors laid out as `[root][cols + 1]`.
pub struct BatchInput {
    pub cols: usize,
    pub data: Vec<Split8>,
}

impl Drop for BatchInput {
    fn drop(&mut self) {
        vrf_primitives::secret::erase(&mut self.data);
    }
}

impl BatchInput {
    /// Allocates a reusable buffer sized for `cols` columns.
    pub fn with_cols(cols: usize) -> Self {
        Self {
            cols,
            data: vec![Split8::default(); DEGREE * (cols + 1)],
        }
    }

    /// Writes 8 transformed polynomials for `slot` into `self.data[n * stride + slot]` as full
    /// 64-byte `Split8` cache lines (zero partial RMWs).
    #[inline]
    fn write_slot_from_8(&mut self, slot: usize, hats: &[[Fq; DEGREE]; BATCH]) {
        let stride = self.cols + 1;
        for n in 0..DEGREE {
            let mut s = Split8::default();
            for l in 0..BATCH {
                let w = SplitWord::from_canonical(hats[l][n].0);
                s.lo[l] = w.lo;
                s.hi[l] = w.hi;
            }
            self.data[n * stride + slot] = s;
        }
    }

    /// Fills this buffer with 8 transformed `(c, z)` pairs using fast register-resident 1-lane
    /// radix-16 Shoup NTTs (zero stack spills, full 64-byte cache-line writes).
    pub fn load_polys(&mut self, c_batch: &[Poly; BATCH], z_batch: &[&[Poly]; BATCH]) {
        let c_hats: [[Fq; DEGREE]; BATCH] = std::array::from_fn(|l| forward_from_poly(&c_batch[l]));
        self.write_slot_from_8(0, &c_hats);

        for col in 0..self.cols {
            let z_hats: [[Fq; DEGREE]; BATCH] =
                std::array::from_fn(|l| forward_from_poly(&z_batch[l][col]));
            self.write_slot_from_8(col + 1, &z_hats);
        }
    }

    /// Fills this buffer with 8 `(c_scalar, z)` pairs where `c` is a constant polynomial
    /// `[c_j, 0, ..., 0]` whose NTT is `[c_j mod q; 256]`, skipping 8 forward NTTs.
    pub fn load_const_c(&mut self, c_scalars: &[i32; BATCH], z_batch: &[&[Poly]; BATCH]) {
        let stride = self.cols + 1;
        let mut c_split = Split8::default();
        for l in 0..BATCH {
            let w = SplitWord::from_canonical(Fq::new(c_scalars[l] as i64).canonical());
            c_split.lo[l] = w.lo;
            c_split.hi[l] = w.hi;
        }
        for n in 0..DEGREE {
            self.data[n * stride] = c_split;
        }

        for col in 0..self.cols {
            let z_hats: [[Fq; DEGREE]; BATCH] =
                std::array::from_fn(|l| forward_from_poly(&z_batch[l][col]));
            self.write_slot_from_8(col + 1, &z_hats);
        }
    }
}

/// Computes `redc_27(t[n] * z[0] + sum_{c=0..cols} a[n, c] * z[c+1])` across 8 responses.
#[cfg(any(
    not(any(
        target_arch = "aarch64",
        all(target_arch = "wasm32", target_feature = "simd128")
    )),
    all(test, target_arch = "aarch64")
))]
#[inline(always)]
fn mac_row_root_portable(
    t_w: SplitWord,
    a_slice: &[SplitWord],
    z_slice: &[Split8],
) -> [i64; BATCH] {
    let mut lo = [0u64; BATCH];
    let mut mid = [0u64; BATCH];
    let mut hi = [0u64; BATCH];

    let tl = t_w.lo as u64;
    let th = t_w.hi as u64;
    let z0 = &z_slice[0];
    for l in 0..BATCH {
        let zl = z0.lo[l] as u64;
        let zh = z0.hi[l] as u64;
        lo[l] = zl * tl;
        mid[l] = zl * th + zh * tl;
        hi[l] = zh * th;
    }

    for c in 0..a_slice.len() {
        let al = a_slice[c].lo as u64;
        let ah = a_slice[c].hi as u64;
        let zc = &z_slice[c + 1];
        for l in 0..BATCH {
            let zl = zc.lo[l] as u64;
            let zh = zc.hi[l] as u64;
            lo[l] += zl * al;
            mid[l] += zl * ah + zh * al;
            hi[l] += zh * ah;
        }
    }

    let mut out = [0i64; BATCH];
    for l in 0..BATCH {
        out[l] = redc_27(lo[l], mid[l], hi[l]);
    }
    out
}

#[cfg(target_arch = "aarch64")]
#[allow(unsafe_code)]
mod neon_mac {
    use std::arch::aarch64::{
        int64x2_t, uint64x2_t, vaddq_s64, vaddq_u64, vandq_u64, vdupq_n_s64, vdupq_n_u64,
        vget_high_u32, vget_low_u32, vld1q_u32, vmlal_n_u32, vmovn_u64, vmull_n_u32,
        vreinterpretq_s64_u64, vreinterpretq_u64_s64, vshrq_n_s64, vshrq_n_u64, vst1q_s64,
        vsubq_s64,
    };

    use super::{BATCH, Split8, SplitWord};
    use crate::params::PRIME;
    use crate::ring::field::{MASK27, Q_HI};

    #[inline(always)]
    unsafe fn redc_27_x2(
        lo: uint64x2_t,
        mid: uint64x2_t,
        hi: uint64x2_t,
        mask27: uint64x2_t,
        q_vec: int64x2_t,
    ) -> int64x2_t {
        unsafe {
            let m1 = vmovn_u64(vandq_u64(lo, mask27));
            let q1 = vmull_n_u32(m1, Q_HI as u32);
            let t1 = vsubq_s64(
                vreinterpretq_s64_u64(vaddq_u64(mid, vshrq_n_u64::<27>(lo))),
                vreinterpretq_s64_u64(q1),
            );
            let m2 = vmovn_u64(vandq_u64(vreinterpretq_u64_s64(t1), mask27));
            let q2 = vmull_n_u32(m2, Q_HI as u32);
            let t2 = vsubq_s64(
                vaddq_s64(vreinterpretq_s64_u64(hi), vshrq_n_s64::<27>(t1)),
                vreinterpretq_s64_u64(q2),
            );
            vaddq_s64(t2, q_vec)
        }
    }

    /// NEON 8-lane 27-bit split Montgomery MAC for one matrix row at one NTT root.
    /// Zero branches, constant-time, bit-exact identical to `mac_row_root_portable`.
    #[inline(always)]
    pub(super) unsafe fn mac_row_root_neon(
        t_w: SplitWord,
        a_slice: &[SplitWord],
        z_slice: &[Split8],
    ) -> [i64; BATCH] {
        // SAFETY: `z_slice.len() == a_slice.len() + 1`, each Split8 holds 8 u32s.
        unsafe {
            let z0 = &z_slice[0];
            let zl0 = vld1q_u32(z0.lo.as_ptr());
            let zl1 = vld1q_u32(z0.lo.as_ptr().add(4));
            let zh0 = vld1q_u32(z0.hi.as_ptr());
            let zh1 = vld1q_u32(z0.hi.as_ptr().add(4));

            let tl = t_w.lo;
            let th = t_w.hi;

            let mut lo0 = vmull_n_u32(vget_low_u32(zl0), tl);
            let mut lo1 = vmull_n_u32(vget_high_u32(zl0), tl);
            let mut lo2 = vmull_n_u32(vget_low_u32(zl1), tl);
            let mut lo3 = vmull_n_u32(vget_high_u32(zl1), tl);

            let mut mid0 = vmlal_n_u32(vmull_n_u32(vget_low_u32(zl0), th), vget_low_u32(zh0), tl);
            let mut mid1 = vmlal_n_u32(vmull_n_u32(vget_high_u32(zl0), th), vget_high_u32(zh0), tl);
            let mut mid2 = vmlal_n_u32(vmull_n_u32(vget_low_u32(zl1), th), vget_low_u32(zh1), tl);
            let mut mid3 = vmlal_n_u32(vmull_n_u32(vget_high_u32(zl1), th), vget_high_u32(zh1), tl);

            let mut hi0 = vmull_n_u32(vget_low_u32(zh0), th);
            let mut hi1 = vmull_n_u32(vget_high_u32(zh0), th);
            let mut hi2 = vmull_n_u32(vget_low_u32(zh1), th);
            let mut hi3 = vmull_n_u32(vget_high_u32(zh1), th);

            let cols = a_slice.len();
            for c in 0..cols {
                let aw = *a_slice.get_unchecked(c);
                let zc = z_slice.get_unchecked(c + 1);
                let zl0 = vld1q_u32(zc.lo.as_ptr());
                let zl1 = vld1q_u32(zc.lo.as_ptr().add(4));
                let zh0 = vld1q_u32(zc.hi.as_ptr());
                let zh1 = vld1q_u32(zc.hi.as_ptr().add(4));

                let al = aw.lo;
                let ah = aw.hi;

                lo0 = vmlal_n_u32(lo0, vget_low_u32(zl0), al);
                lo1 = vmlal_n_u32(lo1, vget_high_u32(zl0), al);
                lo2 = vmlal_n_u32(lo2, vget_low_u32(zl1), al);
                lo3 = vmlal_n_u32(lo3, vget_high_u32(zl1), al);

                mid0 = vmlal_n_u32(mid0, vget_low_u32(zl0), ah);
                mid1 = vmlal_n_u32(mid1, vget_high_u32(zl0), ah);
                mid2 = vmlal_n_u32(mid2, vget_low_u32(zl1), ah);
                mid3 = vmlal_n_u32(mid3, vget_high_u32(zl1), ah);

                mid0 = vmlal_n_u32(mid0, vget_low_u32(zh0), al);
                mid1 = vmlal_n_u32(mid1, vget_high_u32(zh0), al);
                mid2 = vmlal_n_u32(mid2, vget_low_u32(zh1), al);
                mid3 = vmlal_n_u32(mid3, vget_high_u32(zh1), al);

                hi0 = vmlal_n_u32(hi0, vget_low_u32(zh0), ah);
                hi1 = vmlal_n_u32(hi1, vget_high_u32(zh0), ah);
                hi2 = vmlal_n_u32(hi2, vget_low_u32(zh1), ah);
                hi3 = vmlal_n_u32(hi3, vget_high_u32(zh1), ah);
            }

            let mask27 = vdupq_n_u64(MASK27);
            let q_vec = vdupq_n_s64(PRIME);
            let r0 = redc_27_x2(lo0, mid0, hi0, mask27, q_vec);
            let r1 = redc_27_x2(lo1, mid1, hi1, mask27, q_vec);
            let r2 = redc_27_x2(lo2, mid2, hi2, mask27, q_vec);
            let r3 = redc_27_x2(lo3, mid3, hi3, mask27, q_vec);

            let mut out = [0i64; BATCH];
            vst1q_s64(out.as_mut_ptr(), r0);
            vst1q_s64(out.as_mut_ptr().add(2), r1);
            vst1q_s64(out.as_mut_ptr().add(4), r2);
            vst1q_s64(out.as_mut_ptr().add(6), r3);
            out
        }
    }
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[allow(unsafe_code)]
mod wasm_simd_mac {
    use std::arch::wasm32::{
        i64x2_add, i64x2_shr, i64x2_splat, i64x2_sub, u32x4_splat, u64x2_add,
        u64x2_extmul_high_u32x4, u64x2_extmul_low_u32x4, u64x2_shl, u64x2_shr, u64x2_splat, v128,
        v128_and, v128_load, v128_store,
    };
    use std::hint::black_box;

    use super::{BATCH, Split8, SplitWord};
    use crate::params::PRIME;
    use crate::ring::field::{MASK27, Q_HI};

    const _: () = assert!(Q_HI == (1 << 21) - 5);

    #[repr(align(16))]
    struct AlignedBatch([i64; BATCH]);

    /// Exact multiplication by `Q_HI = 2^21 - 5` using shifts and adds/subs — avoids `i64x2.mul`,
    /// which lacks a native NEON instruction on ARM64 V8/JSC and is otherwise slow-emulated.
    #[inline(always)]
    fn mul_q_hi_x2(m: v128) -> v128 {
        let m5 = u64x2_add(black_box(u64x2_shl(m, 2)), m);
        i64x2_sub(black_box(u64x2_shl(m, 21)), m5)
    }

    #[inline(always)]
    fn redc_27_x2(lo: v128, mid: v128, hi: v128, mask27: v128, q_vec: v128) -> v128 {
        let m1 = v128_and(lo, mask27);
        let q1 = mul_q_hi_x2(m1);
        let t1 = i64x2_sub(u64x2_add(mid, u64x2_shr(lo, 27)), q1);
        let m2 = v128_and(t1, mask27);
        let q2 = mul_q_hi_x2(m2);
        let t2 = i64x2_sub(i64x2_add(hi, i64x2_shr(t1, 27)), q2);
        i64x2_add(t2, q_vec)
    }

    /// WebAssembly SIMD128 8-lane 27-bit split Montgomery MAC for one matrix row at one NTT root.
    /// Zero branches, zero floating-point, bit-exact identical to `mac_row_root_portable`.
    ///
    /// Note: `black_box` on the splatted `u32x4` scalars prevents LLVM InstCombine from folding
    /// `u64x2_extmul_{low,high}_u32x4(z, splat(a))` into `i64x2.extend + i64x2.mul` (which
    /// destroys ARM64 V8/JSC performance because NEON has hardware `umull`/`umull2` for `extmul`
    /// but must emulate `i64x2.mul` in ~9 instructions).
    #[inline(always)]
    pub(super) unsafe fn mac_row_root_wasm_simd(
        t_w: SplitWord,
        a_slice: &[SplitWord],
        z_slice: &[Split8],
    ) -> [i64; BATCH] {
        // SAFETY: `z_slice.len() == a_slice.len() + 1`, and `Split8` is `#[repr(align(64))]` so
        // `lo` and `hi` (each 8 × u32 = 32 bytes) are strictly 16-byte aligned for `v128_load`.
        unsafe {
            let z0 = &z_slice[0];
            let zl0 = v128_load(z0.lo.as_ptr() as *const v128);
            let zl1 = v128_load(z0.lo.as_ptr().add(4) as *const v128);
            let zh0 = v128_load(z0.hi.as_ptr() as *const v128);
            let zh1 = v128_load(z0.hi.as_ptr().add(4) as *const v128);

            let tl = black_box(u32x4_splat(t_w.lo));
            let th = black_box(u32x4_splat(t_w.hi));

            let mut lo0 = u64x2_extmul_low_u32x4(zl0, tl);
            let mut lo1 = u64x2_extmul_high_u32x4(zl0, tl);
            let mut lo2 = u64x2_extmul_low_u32x4(zl1, tl);
            let mut lo3 = u64x2_extmul_high_u32x4(zl1, tl);

            let mut mid0 = u64x2_add(
                u64x2_extmul_low_u32x4(zl0, th),
                u64x2_extmul_low_u32x4(zh0, tl),
            );
            let mut mid1 = u64x2_add(
                u64x2_extmul_high_u32x4(zl0, th),
                u64x2_extmul_high_u32x4(zh0, tl),
            );
            let mut mid2 = u64x2_add(
                u64x2_extmul_low_u32x4(zl1, th),
                u64x2_extmul_low_u32x4(zh1, tl),
            );
            let mut mid3 = u64x2_add(
                u64x2_extmul_high_u32x4(zl1, th),
                u64x2_extmul_high_u32x4(zh1, tl),
            );

            let mut hi0 = u64x2_extmul_low_u32x4(zh0, th);
            let mut hi1 = u64x2_extmul_high_u32x4(zh0, th);
            let mut hi2 = u64x2_extmul_low_u32x4(zh1, th);
            let mut hi3 = u64x2_extmul_high_u32x4(zh1, th);

            let cols = a_slice.len();
            for c in 0..cols {
                let aw = *a_slice.get_unchecked(c);
                let zc = z_slice.get_unchecked(c + 1);
                let zl0 = v128_load(zc.lo.as_ptr() as *const v128);
                let zl1 = v128_load(zc.lo.as_ptr().add(4) as *const v128);
                let zh0 = v128_load(zc.hi.as_ptr() as *const v128);
                let zh1 = v128_load(zc.hi.as_ptr().add(4) as *const v128);

                let al = black_box(u32x4_splat(aw.lo));
                let ah = black_box(u32x4_splat(aw.hi));

                lo0 = u64x2_add(lo0, u64x2_extmul_low_u32x4(zl0, al));
                lo1 = u64x2_add(lo1, u64x2_extmul_high_u32x4(zl0, al));
                lo2 = u64x2_add(lo2, u64x2_extmul_low_u32x4(zl1, al));
                lo3 = u64x2_add(lo3, u64x2_extmul_high_u32x4(zl1, al));

                mid0 = u64x2_add(mid0, u64x2_extmul_low_u32x4(zl0, ah));
                mid1 = u64x2_add(mid1, u64x2_extmul_high_u32x4(zl0, ah));
                mid2 = u64x2_add(mid2, u64x2_extmul_low_u32x4(zl1, ah));
                mid3 = u64x2_add(mid3, u64x2_extmul_high_u32x4(zl1, ah));

                mid0 = u64x2_add(mid0, u64x2_extmul_low_u32x4(zh0, al));
                mid1 = u64x2_add(mid1, u64x2_extmul_high_u32x4(zh0, al));
                mid2 = u64x2_add(mid2, u64x2_extmul_low_u32x4(zh1, al));
                mid3 = u64x2_add(mid3, u64x2_extmul_high_u32x4(zh1, al));

                hi0 = u64x2_add(hi0, u64x2_extmul_low_u32x4(zh0, ah));
                hi1 = u64x2_add(hi1, u64x2_extmul_high_u32x4(zh0, ah));
                hi2 = u64x2_add(hi2, u64x2_extmul_low_u32x4(zh1, ah));
                hi3 = u64x2_add(hi3, u64x2_extmul_high_u32x4(zh1, ah));
            }

            let mask27 = u64x2_splat(MASK27);
            let q_vec = i64x2_splat(PRIME);
            let r0 = redc_27_x2(lo0, mid0, hi0, mask27, q_vec);
            let r1 = redc_27_x2(lo1, mid1, hi1, mask27, q_vec);
            let r2 = redc_27_x2(lo2, mid2, hi2, mask27, q_vec);
            let r3 = redc_27_x2(lo3, mid3, hi3, mask27, q_vec);

            let mut out = AlignedBatch([0i64; BATCH]);
            v128_store(out.0.as_mut_ptr() as *mut v128, r0);
            v128_store(out.0.as_mut_ptr().add(2) as *mut v128, r1);
            v128_store(out.0.as_mut_ptr().add(4) as *mut v128, r2);
            v128_store(out.0.as_mut_ptr().add(6) as *mut v128, r3);
            out.0
        }
    }
}

/// Computes 4 consecutive rows of `t·c + A·z` across 8 responses in place (`out[row][lane][n]`),
/// running NEON 27-bit MAC across 8 lanes and fast register-resident 1-lane radix-16 Shoup INTT
/// directly on each contiguous response polynomial.
#[allow(unsafe_code)]
pub fn sum_of_inner_products_batch8_rows4_inplace(
    t_data: &[SplitWord],
    a_data: &[SplitWord],
    row_base: usize,
    input: &BatchInput,
    out: &mut Rows4Batch8,
) {
    let cols = input.cols;
    let stride = cols + 1;
    let t_row_stride = DEGREE;
    let a_row_stride = DEGREE * cols;
    let t_base = row_base * t_row_stride;
    let a_base = row_base * a_row_stride;

    for n in 0..DEGREE {
        let z_slice = &input.data[n * stride..(n + 1) * stride];
        let a_n_off = n * cols;
        for r in 0..4 {
            let t_w = t_data[t_base + r * t_row_stride + n];
            let a_off = a_base + r * a_row_stride + a_n_off;
            let a_slice = &a_data[a_off..a_off + cols];

            #[cfg(target_arch = "aarch64")]
            let reduced = unsafe { neon_mac::mac_row_root_neon(t_w, a_slice, z_slice) };
            #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
            let reduced = unsafe { wasm_simd_mac::mac_row_root_wasm_simd(t_w, a_slice, z_slice) };
            #[cfg(not(any(
                target_arch = "aarch64",
                all(target_arch = "wasm32", target_feature = "simd128")
            )))]
            let reduced = mac_row_root_portable(t_w, a_slice, z_slice);

            for l in 0..BATCH {
                out[r][l][n] = reduced[l];
            }
        }
    }

    for r in 0..4 {
        for l in 0..BATCH {
            inverse_inplace_canonical(&mut out[r][l]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first coefficient is the sum of the whole spectrum, which a hostile key can choose.
    #[test]
    fn a_spectrum_at_half_the_prime_is_summed_exactly() {
        let mut values = [PRIME / 2; DEGREE];
        values[0] = PRIME / 2 - 1;
        inverse_inplace_canonical(&mut values);
        assert_eq!(values[0], (DEGREE as i64 * (PRIME / 2) - 1) % PRIME);
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    #[allow(unsafe_code)]
    fn neon_mac_matches_portable_bit_for_bit() {
        let cols = 36;
        let t_w = SplitWord::from_canonical(PRIME - 1);
        let a_slice: Vec<SplitWord> = (0..cols)
            .map(|c| {
                SplitWord::from_canonical(((c as i64 * 987_654_321_013) + 12345).rem_euclid(PRIME))
            })
            .collect();
        let z_slice: Vec<Split8> = (0..=cols)
            .map(|c| {
                let mut s = Split8::default();
                for l in 0..BATCH {
                    let v = ((c as i64 * 123_456_789 + l as i64 * (PRIME / 7)) + PRIME - 1)
                        .rem_euclid(PRIME);
                    let w = SplitWord::from_canonical(v);
                    s.lo[l] = w.lo;
                    s.hi[l] = w.hi;
                }
                s
            })
            .collect();
        let portable = mac_row_root_portable(t_w, &a_slice, &z_slice);
        let neon = unsafe { neon_mac::mac_row_root_neon(t_w, &a_slice, &z_slice) };
        assert_eq!(portable, neon);
    }
}
