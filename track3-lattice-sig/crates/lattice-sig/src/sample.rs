//! Uniform, ternary and fixed-weight draws from a stream (SPEC.md §2).

use crate::ct::Choice;
use crate::hash::Stream;
use crate::pack::unpack;
use crate::params::{STREAM_BYTES, Shape};
use crate::ring::{DEGREE, Poly, Residues};
use crate::u256::U256;

/// The bytes that [`uniform`] reads at a time.
const BLOCK_BYTES: usize = 168;

/// The entries of a public matrix, row by row, with coefficients Uniform(qᵢ), from a new stream.
/// It may read further than it uses.
pub fn uniform(stream: &mut Stream, shape: Shape) -> Vec<Residues> {
    let rank = shape.rows * shape.columns;
    let size = shape.bits.div_ceil(8);
    let mut entries = vec![[0; DEGREE]; rank];
    let mut filled = 0;
    let mut tries_left = STREAM_BYTES / size;
    // The next `held` tries have been read already, and begin at `place` in the block.
    let mut block = [0; BLOCK_BYTES + 8];
    let (mut held, mut place) = (0, 0);
    while filled < rank * DEGREE && tries_left > 0 {
        if held == 0 {
            let needed = rank * DEGREE - filled;
            held = needed.min(tries_left).min(BLOCK_BYTES / size);
            place = 0;
            stream.fill(&mut block[..held * size]);
        }
        let candidate = unpack(&block, 8 * place, shape.bits);
        held -= 1;
        place += size;
        tries_left -= 1;
        if candidate < shape.modulus {
            entries[filled / DEGREE][filled % DEGREE] = candidate;
            filled += 1;
        }
    }
    entries
}

/// A secret vector with coefficients uniform in {−1, 0, 1}, from a stream of which `used` bytes
/// have been read.
pub fn ternary(stream: &mut Stream, rank: usize, used: usize) -> Vec<Poly> {
    let mut vector = vec![[-1; DEGREE]; rank];
    let mut filled = 0;
    let mut tries_left = STREAM_BYTES - used;
    while filled < rank * DEGREE && tries_left > 0 {
        let mut bytes = [0];
        stream.fill(&mut bytes);
        tries_left -= 1;
        let byte = bytes[0] as i32;
        // Which bytes are skipped says nothing about those that are kept.
        if Choice::negative(byte as i64 - 255).declassify() {
            // This is ⌊byte/3⌋, written so that it cannot compile to a division.
            let third = (byte * 171) >> 9;
            let coefficient = byte - 3 * third - 1;
            vector[filled / DEGREE][filled % DEGREE] = coefficient;
            filled += 1;
        }
    }
    vector
}

/// The bytes that one place of a fixed-weight draw reads.
pub const PLACE_BYTES: usize = 24;

/// A secret vector with exactly `weight` coefficients ±1, and the rest zero.
pub fn fixed_weight(stream: &mut Stream, rank: usize, weight: usize) -> Vec<Poly> {
    let mut vector = vec![[0; DEGREE]; rank];
    let mut weight_left = weight as i64;
    for i in 0..rank * DEGREE {
        let mut bytes = [0; 32];
        stream.fill(&mut bytes[..PLACE_BYTES]);
        let u = U256::from_le_bytes(&bytes);
        let sign = 1 - 2 * u.bits(0, 1) as i64;
        let places_left = (rank * DEGREE - i) as u64;
        let place = ((u >> 1) * U256::from(places_left)).bits(191, 32) as i64;
        let nonzero = Choice::negative(place - weight_left);
        weight_left -= nonzero.select(1, 0);
        vector[i / DEGREE][i % DEGREE] = nonzero.select(sign, 0) as i32;
    }
    vector
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;

    /// Checks that `stream` has given the first `used` bytes of XOF(0, ε).
    fn check_position(mut stream: Stream, used: usize) {
        let mut all = vec![0; used + 16];
        xof(0, &[]).fill(&mut all);
        let mut next = [0; 16];
        stream.fill(&mut next);
        assert_eq!(next, all[used..]);
    }

    #[test]
    fn uniform_draws_stop_at_the_end_of_the_stream() {
        // One try in 2¹⁵ succeeds here, so the stream ends first.
        let mut all = vec![0; STREAM_BYTES];
        xof(0, &[]).fill(&mut all);
        let tries = all
            .as_chunks::<3>()
            .0
            .iter()
            .map(|&[a, b, c]| i64::from_le_bytes([a, b, c & 15, 0, 0, 0, 0, 0]));
        let mut kept: Vec<_> = tries.filter(|&x| x < 32).collect();
        assert!((10..DEGREE).contains(&kept.len()));
        kept.resize(DEGREE, 0);

        let mut stream = xof(0, &[]);
        let shape = Shape {
            rows: 1,
            columns: 1,
            modulus: 32,
            bits: 20,
        };
        assert_eq!(uniform(&mut stream, shape).as_flattened(), kept);
        check_position(stream, STREAM_BYTES / 3 * 3);
    }

    #[test]
    fn ternary_draws_stop_at_the_end_of_the_stream() {
        let mut stream = xof(0, &[]);
        let vector = ternary(&mut stream, 1, STREAM_BYTES - 10);
        assert_eq!(vector[0][10..], [-1; DEGREE - 10]);
        check_position(stream, 10);
    }
}
