//! The entropy coder (SPEC.md §6): range asymmetric numeral systems on a single big integer.
//!
//! Uses 64-bit limbs with active-length tracking (identical bit-for-bit to the base-2¹⁶ reference
//! equations, ~8× faster). The coder sees only public data, and does not take constant time.

use crate::params::BODY_BYTES;
use crate::tables::HINT_FREQUENCIES;

/// The sum of a table's frequencies, which is also the radix of each step.
pub const TOTAL: u32 = 65_536;

/// Number of 64-bit limbs holding an 852-byte integer (`106 * 8 = 848`, plus 4 bytes in limb 106).
const LIMBS: usize = BODY_BYTES.div_ceil(8);
const _: () = assert!(LIMBS == 107);
/// Maximum value allowed in the top limb (limb 106 holds the last 4 bytes of the 852-byte body).
const TOP_LIMIT: u64 = 1u64 << (8 * (BODY_BYTES % 8));
const _: () = assert!(BODY_BYTES % 8 == 4 && TOP_LIMIT == (1u64 << 32));

/// The table of a hint. Like every table here, it lists F(s) for each symbol, and then [`TOTAL`].
pub fn hint_table(bucket: usize) -> [u32; 3] {
    [0, TOTAL - HINT_FREQUENCIES[bucket], TOTAL]
}

/// Reads symbols from a body.
pub struct Decoder {
    /// Big integer in base 2⁶⁴, little-endian.
    limbs: [u64; LIMBS],
    /// Number of active limbs (`>= 1`, with `limbs[len - 1] != 0` whenever `len > 1`).
    len: usize,
}

impl Decoder {
    pub fn new(body: &[u8; BODY_BYTES]) -> Self {
        let mut limbs = [0u64; LIMBS];
        for i in 0..BODY_BYTES / 8 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&body[8 * i..8 * i + 8]);
            limbs[i] = u64::from_le_bytes(b);
        }
        let mut tail = [0u8; 8];
        tail[..BODY_BYTES % 8].copy_from_slice(&body[(BODY_BYTES / 8) * 8..]);
        limbs[LIMBS - 1] = u64::from_le_bytes(tail);

        let mut len = LIMBS;
        while len > 1 && limbs[len - 1] == 0 {
            len -= 1;
        }
        Self { limbs, len }
    }

    /// The number of the next symbol, counting from 0.
    ///
    /// Replaces `M` with `⌊M / 2¹⁶⌋ · f(s) + (M mod 2¹⁶) - F(s)`.
    #[inline]
    pub fn read(&mut self, table: &[u32]) -> usize {
        let point = (self.limbs[0] & 0xffff) as u32;
        let mut symbol = 0;
        while table[symbol + 1] <= point {
            symbol += 1;
        }
        let frequency = (table[symbol + 1] - table[symbol]) as u128;
        let mut carry = (point - table[symbol]) as u128;

        let n = self.len;
        for i in 0..n {
            // `shifted` is limb `i` of `M >> 16`.
            let next_lo = if i + 1 < n {
                self.limbs[i + 1] << 48
            } else {
                0
            };
            let shifted = (self.limbs[i] >> 16) | next_lo;
            let prod = shifted as u128 * frequency + carry;
            self.limbs[i] = prod as u64;
            carry = prod >> 64;
        }
        if carry != 0 {
            debug_assert!(n < LIMBS);
            self.limbs[n] = carry as u64;
            self.len = n + 1;
        } else {
            while self.len > 1 && self.limbs[self.len - 1] == 0 {
                self.len -= 1;
            }
        }
        symbol
    }

    /// Whether the integer has come back to zero, where the encoder began.
    pub fn is_exhausted(&self) -> bool {
        self.len == 1 && self.limbs[0] == 0
    }
}

/// F(s) and f(s) for one symbol.
#[derive(Clone, Copy)]
struct Interval {
    start: u32,
    frequency: u32,
}

/// Collects symbols in the order in which they will be read.
pub struct Encoder {
    symbols: Vec<Interval>,
}

impl Encoder {
    pub fn new() -> Self {
        Self {
            symbols: Vec::with_capacity(20_000),
        }
    }

    /// The symbol must be in the table.
    #[inline]
    pub fn write(&mut self, table: &[u32], symbol: usize) {
        let start = table[symbol];
        let frequency = table[symbol + 1] - start;
        self.symbols.push(Interval { start, frequency });
    }

    /// The body, or `None` if the symbols do not fit in 852 bytes.
    pub fn finish(&self) -> Option<[u8; BODY_BYTES]> {
        let mut limbs = [0u64; LIMBS];
        let mut len = 1usize;
        for &symbol in self.symbols.iter().rev() {
            if !prepend(&mut limbs, &mut len, symbol) {
                return None;
            }
        }
        let mut body = [0u8; BODY_BYTES];
        for i in 0..BODY_BYTES / 8 {
            body[8 * i..8 * i + 8].copy_from_slice(&limbs[i].to_le_bytes());
        }
        let tail = limbs[LIMBS - 1].to_le_bytes();
        body[(BODY_BYTES / 8) * 8..].copy_from_slice(&tail[..BODY_BYTES % 8]);
        Some(body)
    }
}

/// Replaces `M` by `⌊M / f⌋ · 2¹⁶ + (M mod f) + F`, returning `false` if it exceeds 852 bytes.
#[inline]
fn prepend(limbs: &mut [u64; LIMBS], len: &mut usize, symbol: Interval) -> bool {
    let freq = symbol.frequency as u128;
    let n = *len;

    // 1. Divide `limbs[0..n]` by `freq` (top-down), recording remainder `rem`.
    let mut rem = 0u128;
    for i in (0..n).rev() {
        let dividend = (rem << 64) | limbs[i] as u128;
        limbs[i] = (dividend / freq) as u64;
        rem = dividend % freq;
    }

    // 2. Shift quotient left by 16 bits and add `symbol.start + rem` (guaranteed < 2¹⁶).
    let mut carry = symbol.start as u64 + rem as u64;
    for i in 0..n {
        let v = limbs[i];
        limbs[i] = (v << 16) | carry;
        carry = v >> 48;
    }
    if carry != 0 {
        if n >= LIMBS {
            return false;
        }
        limbs[n] = carry;
        *len = n + 1;
    } else {
        while *len > 1 && limbs[*len - 1] == 0 {
            *len -= 1;
        }
    }

    // 3. Check 852-byte bound (`limbs[LIMBS - 1] < 2³²`).
    limbs[LIMBS - 1] < TOP_LIMIT
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;
    use crate::tables::{C_TABLE, Z_TABLE};

    const DIGITS: usize = BODY_BYTES / 2;

    #[test]
    fn every_body_encodes_the_symbols_read_from_it() {
        let mut random = [0; BODY_BYTES];
        xof(0, &[]).fill(&mut random);
        for body in [random, [0; BODY_BYTES], [0xff; BODY_BYTES]] {
            let (mut decoder, mut encoder) = (Decoder::new(&body), Encoder::new());
            while !decoder.is_exhausted() {
                for table in [&C_TABLE[..], &Z_TABLE, &hint_table(0), &hint_table(31)] {
                    encoder.write(table, decoder.read(table));
                }
            }
            assert_eq!(encoder.finish(), Some(body));
        }
    }

    #[test]
    fn each_byte_keeps_the_decoder_from_being_exhausted() {
        assert!(Decoder::new(&[0; BODY_BYTES]).is_exhausted());
        for place in 0..BODY_BYTES {
            let mut body = [0; BODY_BYTES];
            body[place] = 1;
            assert!(!Decoder::new(&body).is_exhausted());
        }
    }

    #[test]
    fn one_symbol_too_many_overflows() {
        // The extreme symbols have frequency 1, so each takes a whole 16-bit digit.
        let encode = |count| {
            let mut encoder = Encoder::new();
            (0..count).for_each(|_| encoder.write(&Z_TABLE, Z_TABLE.len() - 2));
            encoder.finish()
        };
        assert_eq!(encode(DIGITS), Some([0xff; BODY_BYTES]));
        assert_eq!(encode(DIGITS + 1), None);
    }

    #[test]
    fn a_symbol_fits_only_below_its_frequency() {
        for (top, fits) in [(99u16, true), (100u16, false)] {
            let mut body = [0xffu8; BODY_BYTES];
            body[BODY_BYTES - 2..].copy_from_slice(&top.to_le_bytes());
            let dec = Decoder::new(&body);
            let mut limbs = dec.limbs;
            let mut len = dec.len;
            assert_eq!(
                prepend(
                    &mut limbs,
                    &mut len,
                    Interval {
                        start: 5,
                        frequency: 100
                    }
                ),
                fits
            );
        }
    }
}
