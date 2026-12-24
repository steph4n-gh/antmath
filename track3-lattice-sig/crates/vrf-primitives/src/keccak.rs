//! Keccak-f\[1600\], SHAKE128 and SHAKE256 (FIPS 202). Time depends on lengths alone.

/// The round constants of iota.
pub(crate) const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
/// The offsets of rho, by lane.
pub(crate) const RHO: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// SHAKE128 rate in bytes (21 lanes, 1344 bits, capacity 256 bits).
pub const SHAKE128_RATE: usize = 168;
/// SHAKE256 rate in bytes (17 lanes, 1088 bits, capacity 512 bits).
pub const SHAKE256_RATE: usize = 136;

/// Row y of the state after theta, rho, pi and chi, where d holds the sums of theta.
#[inline(always)]
fn keccak_row(a: &[u64; 25], d: &[u64; 5], y: usize, out: &mut [u64; 25]) {
    let mut b = [0u64; 5];
    for x in 0..5 {
        let from = (x + 3 * y) % 5;
        b[x] = (a[from + 5 * x] ^ d[from]).rotate_left(RHO[from + 5 * x]);
    }
    for x in 0..5 {
        out[x + 5 * y] = b[x] ^ (!b[(x + 1) % 5] & b[(x + 2) % 5]);
    }
}

/// One round (FIPS 202, Algorithms 1 to 6), from a into out. Lane x + 5 y holds the bits A[x, y, z].
#[inline(always)]
fn keccak_round(a: &[u64; 25], rc: u64, out: &mut [u64; 25]) {
    let mut c = [0u64; 5];
    for x in 0..5 {
        c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    }
    let mut d = [0u64; 5];
    for x in 0..5 {
        d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
    }
    keccak_row(a, &d, 0, out);
    keccak_row(a, &d, 1, out);
    keccak_row(a, &d, 2, out);
    keccak_row(a, &d, 3, out);
    keccak_row(a, &d, 4, out);
    out[0] ^= rc;
}

/// Portable scalar Keccak-f\[1600\].
#[inline(never)]
pub fn keccak_f_portable(a: &mut [u64; 25]) {
    let mut e = [0u64; 25];
    for i in 0..12 {
        keccak_round(a, RC[2 * i], &mut e);
        keccak_round(&e, RC[2 * i + 1], a);
    }
}

#[cfg(target_arch = "aarch64")]
#[allow(unsafe_code)]
mod aarch64_sha3 {
    use std::arch::aarch64::{
        uint64x2_t, vbcaxq_u64, vdupq_n_u64, veor3q_u64, veorq_u64, vgetq_lane_u64, vld1q_dup_u64,
        vrax1q_u64, vxarq_u64,
    };

    use super::{RC, load, store};

    #[target_feature(enable = "sha3")]
    #[inline]
    unsafe fn permute_regs(s: &mut [uint64x2_t; 25]) {
        for &rc in &RC {
            let c0 = veor3q_u64(veor3q_u64(s[0], s[5], s[10]), s[15], s[20]);
            let c1 = veor3q_u64(veor3q_u64(s[1], s[6], s[11]), s[16], s[21]);
            let c2 = veor3q_u64(veor3q_u64(s[2], s[7], s[12]), s[17], s[22]);
            let c3 = veor3q_u64(veor3q_u64(s[3], s[8], s[13]), s[18], s[23]);
            let c4 = veor3q_u64(veor3q_u64(s[4], s[9], s[14]), s[19], s[24]);

            let d0 = vrax1q_u64(c4, c1);
            let d1 = vrax1q_u64(c0, c2);
            let d2 = vrax1q_u64(c1, c3);
            let d3 = vrax1q_u64(c2, c4);
            let d4 = vrax1q_u64(c3, c0);

            let b00 = veorq_u64(s[0], d0);
            let b01 = vxarq_u64::<20>(s[6], d1);
            let b02 = vxarq_u64::<21>(s[12], d2);
            let b03 = vxarq_u64::<43>(s[18], d3);
            let b04 = vxarq_u64::<50>(s[24], d4);

            let b10 = vxarq_u64::<36>(s[3], d3);
            let b11 = vxarq_u64::<44>(s[9], d4);
            let b12 = vxarq_u64::<61>(s[10], d0);
            let b13 = vxarq_u64::<19>(s[16], d1);
            let b14 = vxarq_u64::<3>(s[22], d2);

            let b20 = vxarq_u64::<63>(s[1], d1);
            let b21 = vxarq_u64::<58>(s[7], d2);
            let b22 = vxarq_u64::<39>(s[13], d3);
            let b23 = vxarq_u64::<56>(s[19], d4);
            let b24 = vxarq_u64::<46>(s[20], d0);

            let b30 = vxarq_u64::<37>(s[4], d4);
            let b31 = vxarq_u64::<28>(s[5], d0);
            let b32 = vxarq_u64::<54>(s[11], d1);
            let b33 = vxarq_u64::<49>(s[17], d2);
            let b34 = vxarq_u64::<8>(s[23], d3);

            let b40 = vxarq_u64::<2>(s[2], d2);
            let b41 = vxarq_u64::<9>(s[8], d3);
            let b42 = vxarq_u64::<25>(s[14], d4);
            let b43 = vxarq_u64::<23>(s[15], d0);
            let b44 = vxarq_u64::<62>(s[21], d1);

            s[0] = veorq_u64(vbcaxq_u64(b00, b02, b01), vdupq_n_u64(rc));
            s[1] = vbcaxq_u64(b01, b03, b02);
            s[2] = vbcaxq_u64(b02, b04, b03);
            s[3] = vbcaxq_u64(b03, b00, b04);
            s[4] = vbcaxq_u64(b04, b01, b00);

            s[5] = vbcaxq_u64(b10, b12, b11);
            s[6] = vbcaxq_u64(b11, b13, b12);
            s[7] = vbcaxq_u64(b12, b14, b13);
            s[8] = vbcaxq_u64(b13, b10, b14);
            s[9] = vbcaxq_u64(b14, b11, b10);

            s[10] = vbcaxq_u64(b20, b22, b21);
            s[11] = vbcaxq_u64(b21, b23, b22);
            s[12] = vbcaxq_u64(b22, b24, b23);
            s[13] = vbcaxq_u64(b23, b20, b24);
            s[14] = vbcaxq_u64(b24, b21, b20);

            s[15] = vbcaxq_u64(b30, b32, b31);
            s[16] = vbcaxq_u64(b31, b33, b32);
            s[17] = vbcaxq_u64(b32, b34, b33);
            s[18] = vbcaxq_u64(b33, b30, b34);
            s[19] = vbcaxq_u64(b34, b31, b30);

            s[20] = vbcaxq_u64(b40, b42, b41);
            s[21] = vbcaxq_u64(b41, b43, b42);
            s[22] = vbcaxq_u64(b42, b44, b43);
            s[23] = vbcaxq_u64(b43, b40, b44);
            s[24] = vbcaxq_u64(b44, b41, b40);
        }
    }

    /// Hardware-accelerated Keccak-f\[1600\] using ARMv8.2-A FEAT_SHA3 (`eor3`, `rax1`, `xar`, `bcax`).
    /// Constant-time: zero data-dependent branches or memory accesses.
    #[target_feature(enable = "sha3")]
    #[inline]
    pub(super) unsafe fn keccak_f_sha3(a: &mut [u64; 25]) {
        // SAFETY: `a` has 25 valid u64 elements; `sha3` feature is checked by the caller.
        unsafe {
            let mut s: [uint64x2_t; 25] = std::array::from_fn(|i| vld1q_dup_u64(a.as_ptr().add(i)));
            permute_regs(&mut s);
            for i in 0..25 {
                a[i] = vgetq_lane_u64::<0>(s[i]);
            }
        }
    }

    /// Absorbs whole `rate`-byte blocks while keeping the 25-lane state resident in NEON registers.
    #[target_feature(enable = "sha3")]
    pub(super) unsafe fn absorb_blocks_sha3(a: &mut [u64; 25], data: &[u8], rate: usize) -> usize {
        // SAFETY: `a` has 25 valid lanes and `lanes <= 21 < 25`; `sha3` feature verified by caller.
        unsafe {
            let mut s: [uint64x2_t; 25] = std::array::from_fn(|i| vld1q_dup_u64(a.as_ptr().add(i)));
            let lanes = rate / 8;
            let mut at = 0;
            while data.len() - at >= rate {
                for lane in 0..lanes {
                    let w = load(data, at + 8 * lane);
                    s[lane] = veorq_u64(s[lane], vdupq_n_u64(w));
                }
                permute_regs(&mut s);
                at += rate;
            }
            for i in 0..25 {
                a[i] = vgetq_lane_u64::<0>(s[i]);
            }
            at
        }
    }

    /// Squeezes whole `rate`-byte blocks while keeping the 25-lane state resident in NEON registers.
    /// `need_first_perm` indicates whether `pos == rate` on entry.
    #[target_feature(enable = "sha3")]
    pub(super) unsafe fn squeeze_blocks_sha3(
        a: &mut [u64; 25],
        out: &mut [u8],
        rate: usize,
        mut need_perm: bool,
    ) -> usize {
        // SAFETY: `a` has 25 valid lanes and `lanes <= 21 < 25`; `sha3` feature verified by caller.
        unsafe {
            let mut s: [uint64x2_t; 25] = std::array::from_fn(|i| vld1q_dup_u64(a.as_ptr().add(i)));
            let lanes = rate / 8;
            let mut at = 0;
            while out.len() - at >= rate {
                if need_perm {
                    permute_regs(&mut s);
                }
                for lane in 0..lanes {
                    store(out, at + 8 * lane, vgetq_lane_u64::<0>(s[lane]));
                }
                at += rate;
                need_perm = true;
            }
            for i in 0..25 {
                a[i] = vgetq_lane_u64::<0>(s[i]);
            }
            at
        }
    }
}

/// Keccak-f\[1600\]. Uses ARMv8.2-A `FEAT_SHA3` when available on AArch64, and portable scalar
/// arithmetic everywhere else.
#[inline]
#[allow(unsafe_code)]
pub fn keccak_f(a: &mut [u64; 25]) {
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("sha3") {
            // SAFETY: `sha3` CPU feature was just verified via runtime detection.
            unsafe { aarch64_sha3::keccak_f_sha3(a) };
            return;
        }
    }
    keccak_f_portable(a);
}

/// The eight bytes from place at, low end first.
#[inline(always)]
pub(crate) fn load(data: &[u8], at: usize) -> u64 {
    let b = &data[at..at + 8];
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

/// Writes a lane as eight bytes from place at, low end first.
#[inline(always)]
pub(crate) fn store(out: &mut [u8], at: usize, lane: u64) {
    out[at..at + 8].copy_from_slice(&lane.to_le_bytes());
}

/// A sponge that takes input. `finish` turns it into a [`Stream`] of output.
#[derive(Clone)]
pub struct Xof {
    state: [u64; 25],
    rate: usize,
    pos: usize,
}

/// A sponge that gives output.
pub struct Stream {
    state: [u64; 25],
    rate: usize,
    pos: usize,
}

impl Xof {
    /// SHAKE128 (rate 168 bytes / 21 lanes, capacity 256 bits).
    #[inline]
    pub fn shake128() -> Self {
        Self {
            state: [0; 25],
            rate: SHAKE128_RATE,
            pos: 0,
        }
    }

    /// SHAKE256 (rate 136 bytes / 17 lanes, capacity 512 bits).
    #[inline]
    pub fn shake256() -> Self {
        Self {
            state: [0; 25],
            rate: SHAKE256_RATE,
            pos: 0,
        }
    }

    /// The sponge rate in bytes (168 for SHAKE128, 136 for SHAKE256).
    #[inline]
    pub const fn rate(&self) -> usize {
        self.rate
    }

    #[inline]
    fn xor(&mut self, at: usize, byte: u8) {
        self.state[at / 8] ^= (byte as u64) << (8 * (at % 8));
    }

    /// Appends data to the input, using full-rate block absorption whenever aligned.
    #[inline]
    #[allow(unsafe_code)]
    pub fn absorb(&mut self, data: &[u8]) {
        let mut at = 0;
        let len = data.len();

        // Align `self.pos` to a full block boundary if we have enough bytes.
        if self.pos != 0 && len >= self.rate - self.pos {
            let need = self.rate - self.pos;
            while at < need {
                if self.pos % 8 == 0 && need - at >= 8 {
                    self.state[self.pos / 8] ^= load(data, at);
                    at += 8;
                    self.pos += 8;
                } else {
                    self.xor(self.pos, data[at]);
                    at += 1;
                    self.pos += 1;
                }
            }
            keccak_f(&mut self.state);
            self.pos = 0;
        }

        // Fast path: absorb complete rate blocks directly into state lanes.
        if len - at >= self.rate {
            #[cfg(target_arch = "aarch64")]
            if std::arch::is_aarch64_feature_detected!("sha3") {
                // SAFETY: `sha3` CPU feature was verified above.
                at += unsafe {
                    aarch64_sha3::absorb_blocks_sha3(&mut self.state, &data[at..], self.rate)
                };
            }
            let lanes = self.rate / 8;
            while len - at >= self.rate {
                for lane in 0..lanes {
                    self.state[lane] ^= load(data, at + 8 * lane);
                }
                keccak_f(&mut self.state);
                at += self.rate;
            }
        }

        // Remainder (< rate bytes).
        while at < len {
            if self.pos % 8 == 0 && len - at >= 8 {
                self.state[self.pos / 8] ^= load(data, at);
                at += 8;
                self.pos += 8;
            } else {
                self.xor(self.pos, data[at]);
                at += 1;
                self.pos += 1;
            }
            if self.pos == self.rate {
                keccak_f(&mut self.state);
                self.pos = 0;
            }
        }
    }

    /// Appends data and hands the sponge back.
    #[must_use]
    #[inline]
    pub fn with(mut self, data: &[u8]) -> Self {
        self.absorb(data);
        self
    }

    /// Pads the input with the FIPS 202 SHAKE domain separator (`0x1F`) and turns to output.
    pub fn finish(mut self) -> Stream {
        self.xor(self.pos, 0x1f);
        self.xor(self.rate - 1, 0x80);
        keccak_f(&mut self.state);
        Stream {
            state: self.state,
            rate: self.rate,
            pos: 0,
        }
    }
}

impl Drop for Xof {
    fn drop(&mut self) {
        crate::secret::erase(&mut self.state);
    }
}

impl Drop for Stream {
    fn drop(&mut self) {
        crate::secret::erase(&mut self.state);
    }
}

impl Stream {
    /// The next byte.
    #[inline]
    pub fn byte(&mut self) -> u8 {
        if self.pos == self.rate {
            keccak_f(&mut self.state);
            self.pos = 0;
        }
        let byte = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
        self.pos += 1;
        byte
    }

    /// Fills `out` with the next bytes, using full-rate block squeezing whenever aligned.
    #[inline]
    #[allow(unsafe_code)]
    pub fn squeeze(&mut self, out: &mut [u8]) {
        let mut at = 0;
        let len = out.len();

        // Drain any partially consumed current block first.
        if self.pos != 0 && self.pos < self.rate {
            let take = (self.rate - self.pos).min(len);
            while at < take {
                if self.pos % 8 == 0 && take - at >= 8 {
                    store(out, at, self.state[self.pos / 8]);
                    at += 8;
                    self.pos += 8;
                } else {
                    out[at] = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
                    at += 1;
                    self.pos += 1;
                }
            }
            if at == len {
                return;
            }
        }

        // Fast path: full rate blocks.
        if len - at >= self.rate {
            #[cfg(target_arch = "aarch64")]
            if std::arch::is_aarch64_feature_detected!("sha3") {
                // SAFETY: `sha3` CPU feature was verified above.
                let squeezed = unsafe {
                    aarch64_sha3::squeeze_blocks_sha3(
                        &mut self.state,
                        &mut out[at..],
                        self.rate,
                        self.pos == self.rate,
                    )
                };
                if squeezed > 0 {
                    at += squeezed;
                    self.pos = self.rate;
                }
            }
            let lanes = self.rate / 8;
            while len - at >= self.rate {
                if self.pos == self.rate {
                    keccak_f(&mut self.state);
                    self.pos = 0;
                }
                for lane in 0..lanes {
                    store(out, at + 8 * lane, self.state[lane]);
                }
                at += self.rate;
                self.pos = self.rate;
            }
        }

        // Remainder (< rate bytes).
        while at < len {
            if self.pos == self.rate {
                keccak_f(&mut self.state);
                self.pos = 0;
            }
            if self.pos % 8 == 0 && len - at >= 8 {
                store(out, at, self.state[self.pos / 8]);
                at += 8;
                self.pos += 8;
            } else {
                out[at] = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
                at += 1;
                self.pos += 1;
            }
        }
    }

    /// The next N bytes.
    #[inline]
    pub fn read<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0; N];
        self.squeeze(&mut out);
        out
    }
}

/// Dedicated SHAKE256 (FIPS 202) extendable-output function.
///
/// Uses Keccak-f\[1600\] with rate 136 bytes (17 lanes), capacity 512 bits, and the `0x1F` SHAKE
/// domain separator.
#[derive(Clone)]
pub struct Shake256(Xof);

impl Shake256 {
    /// Rate in bytes (136 bytes / 17 lanes).
    pub const RATE: usize = SHAKE256_RATE;

    /// Creates a fresh SHAKE256 sponge.
    #[inline]
    pub fn new() -> Self {
        Self(Xof::shake256())
    }

    /// Absorbs `data` into the sponge.
    #[inline]
    pub fn absorb(&mut self, data: &[u8]) {
        self.0.absorb(data);
    }

    /// Absorbs `data` and returns the updated sponge.
    #[must_use]
    #[inline]
    pub fn with(mut self, data: &[u8]) -> Self {
        self.0.absorb(data);
        self
    }

    /// Finalizes absorption and returns an output [`Stream`].
    #[inline]
    pub fn finish(self) -> Stream {
        self.0.finish()
    }

    /// One-shot SHAKE256 digest of fixed length `N`.
    #[inline]
    pub fn hash<const N: usize>(data: &[u8]) -> [u8; N] {
        Self::new().with(data).finish().read::<N>()
    }
}

impl Default for Shake256 {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keccak_f_matches_portable_reference() {
        for seed in 0u64..16 {
            let mut a: [u64; 25] = std::array::from_fn(|i| {
                (seed.wrapping_add(1))
                    .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                    .wrapping_add((i as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9))
            });
            let mut b = a;
            keccak_f(&mut a);
            keccak_f_portable(&mut b);
            assert_eq!(a, b);
        }
    }
}
