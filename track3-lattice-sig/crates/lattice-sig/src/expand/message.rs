//! The 128 tests, their first message and its challenge.
//!
//! Fuses Layer 6 → Layer 7 + `Dot` via `fan_stream` with a single reusable `ExpandScratch`
//! workspace shared across all attempts in `prove` (eliminating ~9 MB of per-proof allocations).

use super::fan::fan_stream;
use crate::claim::Claim;
use crate::ct::{Choice, RangeChecks};
use crate::function::{HashedInput, SCALAR_BYTES};
use crate::hash;
use crate::keys::PublicKey;
use crate::params::{BINDING_ROWS, RANKS, SCALARS, SCALE_BITS, SLACK_BITS, TESTS};
use crate::ring::{BATCH, BatchInput, DEGREE, Poly, Rows4Batch8};
use crate::u256::U256;

const SCALE: i32 = 1 << SCALE_BITS;
const BINDING_CELL_BYTES: usize = 3;
const BINDING_TEST_BYTES: usize = BINDING_ROWS * DEGREE * BINDING_CELL_BYTES;
const VALUE_TEST_BYTES: usize = SCALARS * SCALAR_BYTES;
#[cfg(test)]
const BYTES_PER_TEST: usize = BINDING_TEST_BYTES + VALUE_TEST_BYTES;

/// Reusable scratch buffers shared across Fan, Layer 7, and all proving attempts.
pub struct ExpandScratch {
    input_fan: BatchInput,
    input7: BatchInput,
    phase4_buf: Box<Rows4Batch8>,
    kids: Box<[[[Poly; 36]; BATCH]; 2]>,
    binding_batch: Vec<u8>,
    second_half_binding: Vec<u8>,
    value_buf: Vec<u8>,
}

impl ExpandScratch {
    pub fn new() -> Self {
        Self {
            input_fan: BatchInput::with_cols(RANKS[3]),
            input7: BatchInput::with_cols(RANKS[6]),
            phase4_buf: Box::new([[[0i64; DEGREE]; BATCH]; 4]),
            kids: Box::new([[[[0i32; DEGREE]; 36]; BATCH]; 2]),
            binding_batch: vec![0u8; BATCH * BINDING_TEST_BYTES],
            second_half_binding: vec![0u8; 64 * BINDING_TEST_BYTES],
            value_buf: vec![0u8; TESTS * VALUE_TEST_BYTES],
        }
    }
}

#[cfg(test)]
pub struct FirstMessage {
    pub bytes: Vec<u8>,
    pub guard_passed: Choice,
}

/// Computes the 128-bit challenge directly: streams tests `0..64` binding cells into the sponge as
/// each Layer-6 batch completes, buffers tests `64..128` binding cells (393 kB) and value cells
/// (12.8 kB), and absorbs them at the end.
pub fn challenge_direct(
    key: &PublicKey,
    input: &HashedInput,
    claim: &Claim,
    c: &Poly,
    stretched: Vec<Poly>,
    scratch: &mut ExpandScratch,
) -> Challenge {
    let mut xof = input.hash.xof(hash::CHALLENGE);
    let length = claim.as_bytes().len();
    xof.absorb(&(length as u16).to_le_bytes());
    xof.absorb(claim.as_bytes());

    let unit_bits = claim.unit_bits();
    let round_bits = unit_bits + SLACK_BITS;
    let centres = claim.centres();
    let mut dummy_guard = RangeChecks::new();

    let ExpandScratch {
        input_fan,
        input7,
        phase4_buf,
        kids,
        binding_batch,
        second_half_binding,
        value_buf,
    } = scratch;

    fan_stream::<false>(
        key,
        c,
        stretched,
        &mut dummy_guard,
        input_fan,
        phase4_buf,
        kids,
        |j_base, d, kids_d, phase4_buf, _| {
            let test_base = j_base + d * 64;
            let c_scalars: [i32; BATCH] = std::array::from_fn(|l| c[test_base + l]);
            let z_refs: [&[Poly]; BATCH] = std::array::from_fn(|l| kids_d[l].as_slice());

            input7.load_const_c(&c_scalars, &z_refs);
            let dst_slice: &mut [u8] = if d == 0 {
                binding_batch.as_mut_slice()
            } else {
                &mut second_half_binding
                    [j_base * BINDING_TEST_BYTES..(j_base + BATCH) * BINDING_TEST_BYTES]
            };

            for chunk in 0..2 {
                let row_base = chunk * 4;
                key.phase_rows4_batch8_inplace(6, row_base, input7, phase4_buf);
                for r in 0..4 {
                    let row = row_base + r;
                    for l in 0..BATCH {
                        let phase = &phase4_buf[r][l];
                        let dst = &mut dst_slice[l * BINDING_TEST_BYTES
                            + row * DEGREE * BINDING_CELL_BYTES
                            ..l * BINDING_TEST_BYTES + (row + 1) * DEGREE * BINDING_CELL_BYTES];
                        for n in 0..DEGREE {
                            let cell = (phase[n] >> SCALE_BITS) as u32;
                            dst[3 * n] = cell as u8;
                            dst[3 * n + 1] = (cell >> 8) as u8;
                            dst[3 * n + 2] = (cell >> 16) as u8;
                        }
                    }
                }
            }
            if d == 0 {
                xof.absorb(binding_batch);
            }

            let dots = input.dot_batch8(&z_refs);
            for l in 0..BATCH {
                let j = test_base + l;
                let cj = U256::from(c_scalars[l] as i64);
                let out = &mut value_buf[j * VALUE_TEST_BYTES..(j + 1) * VALUE_TEST_BYTES];
                for i in 0..SCALARS {
                    let psi = dots[l][i] - centres[i] * cj;
                    let cell = psi.round_down(round_bits);
                    out[i * SCALAR_BYTES..(i + 1) * SCALAR_BYTES]
                        .copy_from_slice(&cell.to_le_bytes()[..SCALAR_BYTES]);
                }
            }
        },
    );

    xof.absorb(second_half_binding);
    xof.absorb(value_buf);
    Challenge(xof.finish().read::<{ TESTS / 8 }>())
}

/// Runs Fan and all 128 tests in constant time solely to evaluate the prover's guard (SPEC.md §7,
/// step 5). Formats and hashes zero bytes.
pub fn guard_check(
    key: &PublicKey,
    input: &HashedInput,
    claim: &Claim,
    c: &Poly,
    stretched: Vec<Poly>,
    scratch: &mut ExpandScratch,
) -> Choice {
    let mut guard = RangeChecks::new();
    let unit_bits = claim.unit_bits();
    let centres = claim.centres();

    let ExpandScratch {
        input_fan,
        input7,
        phase4_buf,
        kids,
        ..
    } = scratch;

    fan_stream::<true>(
        key,
        c,
        stretched,
        &mut guard,
        input_fan,
        phase4_buf,
        kids,
        |j_base, d, kids_d, phase4_buf, guard| {
            let test_base = j_base + d * 64;
            let c_scalars: [i32; BATCH] = std::array::from_fn(|l| c[test_base + l]);
            let odds: [i32; BATCH] = std::array::from_fn(|l| c_scalars[l] & 1);
            let z_refs: [&[Poly]; BATCH] = std::array::from_fn(|l| kids_d[l].as_slice());

            input7.load_const_c(&c_scalars, &z_refs);
            for chunk in 0..2 {
                key.phase_rows4_batch8_inplace(6, chunk * 4, input7, phase4_buf);
                for r in 0..4 {
                    for l in 0..BATCH {
                        let phase = &phase4_buf[r][l];
                        let odd = odds[l];
                        for n in 0..DEGREE {
                            guard.keeps_from_ends(
                                (phase[n] & (SCALE as i64 - 1)) as i32,
                                odd,
                                SCALE,
                            );
                        }
                    }
                }
            }

            let dots = input.dot_batch8(&z_refs);
            for l in 0..BATCH {
                let cj = U256::from(c_scalars[l] as i64);
                let odd = odds[l];
                for i in 0..SCALARS {
                    let psi = dots[l][i] - centres[i] * cj;
                    let half_units = psi.bits(unit_bits - 1, SLACK_BITS + 1) as i32;
                    guard.keeps_from_ends(half_units, odd, 2 << SLACK_BITS);
                }
            }
        },
    );

    guard.passed()
}

/// Materializes the full first message bytes (used by upstream intermediate-value vector tests).
#[cfg(test)]
pub fn first_message(
    key: &PublicKey,
    input: &HashedInput,
    claim: &Claim,
    c: &Poly,
    stretched: Vec<Poly>,
) -> FirstMessage {
    let mut guard = RangeChecks::new();
    let length = claim.as_bytes().len();
    let mut bytes = Vec::with_capacity(2 + length + TESTS * BYTES_PER_TEST);
    bytes.extend_from_slice(&(length as u16).to_le_bytes());
    bytes.extend_from_slice(claim.as_bytes());
    let binding_start = bytes.len();
    bytes.resize(
        binding_start + TESTS * BINDING_TEST_BYTES + TESTS * VALUE_TEST_BYTES,
        0,
    );
    let value_start = binding_start + TESTS * BINDING_TEST_BYTES;

    let mut scratch = ExpandScratch::new();
    let unit_bits = claim.unit_bits();
    let round_bits = unit_bits + SLACK_BITS;
    let centres = claim.centres();

    let ExpandScratch {
        input_fan,
        input7,
        phase4_buf,
        kids,
        ..
    } = &mut scratch;

    fan_stream::<true>(
        key,
        c,
        stretched,
        &mut guard,
        input_fan,
        phase4_buf,
        kids,
        |j_base, d, kids_d, phase4_buf, guard| {
            let test_base = j_base + d * 64;
            let c_scalars: [i32; BATCH] = std::array::from_fn(|l| c[test_base + l]);
            let odds: [i32; BATCH] = std::array::from_fn(|l| c_scalars[l] & 1);
            let z_refs: [&[Poly]; BATCH] = std::array::from_fn(|l| kids_d[l].as_slice());

            input7.load_const_c(&c_scalars, &z_refs);
            for chunk in 0..2 {
                let row_base = chunk * 4;
                key.phase_rows4_batch8_inplace(6, row_base, input7, phase4_buf);
                for r in 0..4 {
                    let row = row_base + r;
                    for l in 0..BATCH {
                        let phase = &phase4_buf[r][l];
                        let odd = odds[l];
                        let j = test_base + l;
                        let off = binding_start
                            + j * BINDING_TEST_BYTES
                            + row * DEGREE * BINDING_CELL_BYTES;
                        let dst = &mut bytes[off..off + DEGREE * BINDING_CELL_BYTES];
                        for n in 0..DEGREE {
                            guard.keeps_from_ends(
                                (phase[n] & (SCALE as i64 - 1)) as i32,
                                odd,
                                SCALE,
                            );
                            let cell = (phase[n] >> SCALE_BITS) as u32;
                            dst[3 * n] = cell as u8;
                            dst[3 * n + 1] = (cell >> 8) as u8;
                            dst[3 * n + 2] = (cell >> 16) as u8;
                        }
                    }
                }
            }

            let dots = input.dot_batch8(&z_refs);
            for l in 0..BATCH {
                let j = test_base + l;
                let cj = U256::from(c_scalars[l] as i64);
                let odd = odds[l];
                let off = value_start + j * VALUE_TEST_BYTES;
                for i in 0..SCALARS {
                    let psi = dots[l][i] - centres[i] * cj;
                    let cell = psi.round_down(round_bits);
                    bytes[off + i * SCALAR_BYTES..off + (i + 1) * SCALAR_BYTES]
                        .copy_from_slice(&cell.to_le_bytes()[..SCALAR_BYTES]);
                    let half_units = psi.bits(unit_bits - 1, SLACK_BITS + 1) as i32;
                    guard.keeps_from_ends(half_units, odd, 2 << SLACK_BITS);
                }
            }
        },
    );

    FirstMessage {
        bytes,
        guard_passed: guard.passed(),
    }
}

#[cfg(test)]
pub fn challenge(input: &HashedInput, message: &FirstMessage) -> Challenge {
    let mut bits = [0; TESTS / 8];
    input
        .hash
        .stream(hash::CHALLENGE, &message.bytes)
        .fill(&mut bits);
    Challenge(bits)
}

/// One bit for each test.
pub struct Challenge(pub [u8; TESTS / 8]);

impl Challenge {
    /// Bit `j`, which the prover must keep secret in case it drops the attempt.
    pub fn bit(&self, j: usize) -> Choice {
        Choice::odd((self.0[j / 8] >> (j % 8)) as u64)
    }

    /// Whether the coefficients of a public c have these bits as their parities.
    pub fn is_answered_by(&self, c: &Poly) -> bool {
        let mut all = true;
        for j in 0..TESTS {
            all &= self.bit(j).declassify() == (c[j] & 1 == 1);
        }
        all
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::SecretKey;

    #[test]
    fn each_parity_must_match_its_bit() {
        let challenge = Challenge([0x35; TESTS / 8]);
        let answer: Poly = std::array::from_fn(|j| ((0x35 >> (j % 8)) & 1) - 2 * (j as i32 % 3));
        assert!(challenge.is_answered_by(&answer));
        for j in 0..TESTS {
            let mut other = answer;
            other[j] += 1;
            assert!(!challenge.is_answered_by(&other));
        }
    }

    #[test]
    fn the_guard_on_values_keeps_one_half_unit_from_the_top() {
        let input = HashedInput::new(SecretKey::from_seed(&[0; 32]).public_key(), &[]);
        for scalar in 0..SCALARS {
            for (low, c, passes) in [(0, 1, false), (1, 1, true), (0, -1, true), (0, 2, true)] {
                let mut bytes = [0x57; 12 * SCALARS];
                bytes[12 * scalar..][..2].copy_from_slice(&[low, 0]);
                let (claim, mut guard) = (Claim::from_bytes(&bytes).unwrap(), RangeChecks::new());
                let dot = input.dot(&[[0; DEGREE]; RANKS[6]]);
                let unit_bits = claim.unit_bits();
                for i in 0..SCALARS {
                    let psi = dot[i] - claim.centres()[i] * U256::from(c as i64);
                    let half_units = psi.bits(unit_bits - 1, SLACK_BITS + 1) as i32;
                    guard.keeps_from_ends(half_units, c & 1, 2 << SLACK_BITS);
                }
                assert_eq!(guard.passed().declassify(), passes);
            }
        }
    }

    #[test]
    fn streaming_challenge_and_guard_match_materialized_first_message() {
        let sk = SecretKey::from_seed(&[5; 32]);
        let pk = sk.public_key();
        let proof = sk.prove(b"stream-check", &[9; 32]).unwrap();
        let (resp, stretched, ok) = crate::verify::decode(pk, &proof.body);
        assert!(ok);
        let input = HashedInput::new(pk, b"stream-check");
        let fm = first_message(pk, &input, &proof.claim, &resp.c, stretched.clone());
        let ch_mat = challenge(&input, &fm);
        let mut scratch = ExpandScratch::new();
        let ch_dir = challenge_direct(
            pk,
            &input,
            &proof.claim,
            &resp.c,
            stretched.clone(),
            &mut scratch,
        );
        let g_dir = guard_check(pk, &input, &proof.claim, &resp.c, stretched, &mut scratch);
        assert_eq!(ch_mat.0, ch_dir.0);
        assert_eq!(fm.guard_passed.declassify(), g_dir.declassify());
    }
}
