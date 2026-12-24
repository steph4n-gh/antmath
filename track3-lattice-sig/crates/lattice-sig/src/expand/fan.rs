//! Fan: layers 3 to 6 split one response, with a polynomial challenge, into 128 with integer ones.
//!
//! Layers 3–5 expand 1 → 4 → 16 → 64 vectors of rank 9 (576 kB total). Layer 6 is streamed in
//! batches of 8 parents producing 2×8 children of rank 36 into a single reusable 589 kB buffer so
//! the caller can immediately run Layer 7 and `Dot` while the children stay hot in L2 cache.

use crate::ct::RangeChecks;
use crate::keys::PublicKey;
use crate::params::{FAN_LAYERS, FanLayer, MAX_QUOTIENT, RANKS, SCALE_BITS};
use crate::ring::{BATCH, BatchInput, DEGREE, Poly, Residues, Rows4Batch8};

const SCALE: i32 = 33_554_432;
const _: () = assert!(SCALE == 1 << SCALE_BITS);

impl FanLayer {
    /// Sets part `to` of `target` to part `from` of `source`. Part a of f holds the coefficients
    /// that Pₐ(f) keeps (SPEC.md §3).
    #[inline(always)]
    pub fn copy_part(self, source: &Poly, from: usize, target: &mut Poly, to: usize) {
        let period = self.radix * self.stride;
        for run in 0..DEGREE / period {
            let (src, dst) = (
                run * period + from * self.stride,
                run * period + to * self.stride,
            );
            for k in 0..self.stride {
                target[dst + k] = source[src + k];
            }
        }
    }
}

/// c⁽ʲ⁾, the share of the challenge that response `j` of `stride` answers.
fn challenge_share(c: &Poly, j: usize, stride: usize) -> Poly {
    let mut share = [0; DEGREE];
    for n in 0..DEGREE / stride {
        share[n * stride] = c[j + n * stride];
    }
    share
}

/// h(j, τ), the number of odd coefficients in that share.
fn guard_band(c: &Poly, j: usize, stride: usize) -> i32 {
    let mut count = 0;
    for n in 0..DEGREE / stride {
        count += c[j + n * stride] & 1;
    }
    count
}

/// ⌊φ/Δ⌋ for a single polynomial.
#[inline(always)]
pub(super) fn round<const CHECK_GUARD: bool>(
    phase: &Residues,
    band: i32,
    guard: &mut RangeChecks,
) -> Poly {
    if CHECK_GUARD {
        for n in 0..DEGREE {
            guard.keeps_from_ends((phase[n] & (SCALE as i64 - 1)) as i32, band, SCALE);
        }
    }
    let mut rounded = [0; DEGREE];
    for n in 0..DEGREE {
        rounded[n] = (phase[n] >> SCALE_BITS) as i32;
    }
    rounded
}

/// Runs Fan layers 3–6 using caller-provided scratch buffers, invoking
/// `on_batch(j_base, d, &kids, phase4_buf, guard)` for each of the 8 batches of Layer 6
/// (`j_base ∈ {0, 8, ..., 56}`) and each branch `d ∈ {0, 1}`.
#[allow(clippy::too_many_arguments)]
pub(super) fn fan_stream<const CHECK_GUARD: bool>(
    key: &PublicKey,
    c: &Poly,
    z: Vec<Poly>,
    guard: &mut RangeChecks,
    input_fan: &mut BatchInput,
    phase4_buf: &mut Rows4Batch8,
    kids: &mut [[[Poly; 36]; BATCH]; 2],
    mut on_batch: impl FnMut(usize, usize, &[[Poly; 36]; BATCH], &mut Rows4Batch8, &mut RangeChecks),
) {
    // Layers 3, 4, 5: 1 -> 4 -> 16 -> 64 responses of rank 9 (<= 576 kB)
    let mut responses = vec![z];
    for i in 0..3 {
        responses = fan_layer_small::<CHECK_GUARD>(
            key,
            FAN_LAYERS[i],
            c,
            &responses,
            guard,
            input_fan,
            phase4_buf,
        );
    }

    // Layer 6 (stride = 64, radix = 2, rank = 36, rows = 72): stream 8 batches of 8 parents.
    let layer = FAN_LAYERS[3];
    let stride = layer.stride; // 64
    let radix = layer.radix; // 2
    let rank = RANKS[layer.number]; // 36
    let rows = radix * rank; // 72
    let period = radix * stride; // 128

    let mut j_base = 0;
    while j_base < stride {
        let c_batch: [Poly; BATCH] =
            std::array::from_fn(|l| challenge_share(c, j_base + l, stride));
        let z_batch: [&[Poly]; BATCH] = std::array::from_fn(|l| responses[j_base + l].as_slice());
        let band_in: [i32; BATCH] = std::array::from_fn(|l| guard_band(c, j_base + l, stride));

        input_fan.load_polys(&c_batch, &z_batch);

        let mut row_base = 0;
        while row_base < rows {
            key.phase_rows4_batch8_inplace(layer.number - 1, row_base, input_fan, phase4_buf);
            for r in 0..4 {
                let row = row_base + r;
                let (a, elem) = (row / rank, row % rank);
                for l in 0..BATCH {
                    let phase = &phase4_buf[r][l];
                    if CHECK_GUARD {
                        let band = band_in[l];
                        for n in 0..DEGREE {
                            guard.keeps_from_ends(
                                (phase[n] & (SCALE as i64 - 1)) as i32,
                                band,
                                SCALE,
                            );
                        }
                    }
                    for d in 0..2 {
                        let dst = &mut kids[d][l][elem];
                        for run in 0..2 {
                            let src_off = run * 128 + d * 64;
                            let dst_off = run * 128 + a * 64;
                            for k in 0..64 {
                                dst[dst_off + k] = (phase[src_off + k] >> SCALE_BITS) as i32;
                            }
                        }
                    }
                }
            }
            row_base += 4;
        }

        if CHECK_GUARD {
            for d in 0..2 {
                for l in 0..BATCH {
                    let child_idx = j_base + l + d * stride;
                    let band_out = guard_band(c, child_idx, period);
                    for elem in 0..rank {
                        for n in 0..DEGREE {
                            guard.keeps_from_ends(kids[d][l][elem][n], band_out, MAX_QUOTIENT);
                        }
                    }
                }
            }
        }

        on_batch(j_base, 0, &kids[0], phase4_buf, guard);
        on_batch(j_base, 1, &kids[1], phase4_buf, guard);

        j_base += BATCH;
    }
}

/// Public test entry point matching the original `fan` signature.
#[cfg(test)]
pub fn fan(key: &PublicKey, c: &Poly, z: Vec<Poly>, guard: &mut RangeChecks) -> Vec<Vec<Poly>> {
    let mut responses = vec![Vec::new(); 128];
    let mut input_fan = BatchInput::with_cols(RANKS[3]);
    let mut phase4_buf: Box<Rows4Batch8> = Box::new([[[0i64; DEGREE]; BATCH]; 4]);
    let mut kids: Box<[[[Poly; 36]; BATCH]; 2]> = Box::new([[[[0i32; DEGREE]; 36]; BATCH]; 2]);
    fan_stream::<true>(
        key,
        c,
        z,
        guard,
        &mut input_fan,
        &mut phase4_buf,
        &mut kids,
        |j_base, d, kids, _, _| {
            for l in 0..BATCH {
                responses[j_base + d * 64 + l] = kids[l].to_vec();
            }
        },
    );
    responses
}

fn fan_layer_small<const CHECK_GUARD: bool>(
    key: &PublicKey,
    layer: FanLayer,
    c: &Poly,
    responses: &[Vec<Poly>],
    guard: &mut RangeChecks,
    input_buf: &mut BatchInput,
    phase4_buf: &mut Rows4Batch8,
) -> Vec<Vec<Poly>> {
    let (radix, stride) = (layer.radix, layer.stride);
    let rank = RANKS[layer.number];
    let rows = radix * rank;
    let total_children = radix * stride;
    let mut children: Vec<Vec<Poly>> = (0..total_children)
        .map(|_| vec![[0; DEGREE]; rank])
        .collect();

    if stride == 1 {
        let phase = key.phase(layer.number - 1, challenge_share(c, 0, 1), &responses[0]);
        let band_in = guard_band(c, 0, 1);
        for row in 0..rows {
            let rounded = round::<CHECK_GUARD>(&phase[row], band_in, guard);
            let (a, elem) = (row / rank, row % rank);
            for d in 0..radix {
                layer.copy_part(&rounded, d, &mut children[d][elem], a);
            }
        }
        if CHECK_GUARD {
            for d in 0..radix {
                let band_out = guard_band(c, d, radix);
                for elem in 0..rank {
                    for n in 0..DEGREE {
                        guard.keeps_from_ends(children[d][elem][n], band_out, MAX_QUOTIENT);
                    }
                }
            }
        }
        return children;
    }

    let layer_idx = layer.number - 1;
    let period = radix * stride;
    let runs = DEGREE / period;
    let zero_poly = [0i32; DEGREE];

    let mut j_base = 0;
    while j_base < stride {
        let active = (stride - j_base).min(BATCH);
        let c_batch: [Poly; BATCH] = std::array::from_fn(|l| {
            if l < active {
                challenge_share(c, j_base + l, stride)
            } else {
                zero_poly
            }
        });
        let z_batch: [&[Poly]; BATCH] = std::array::from_fn(|l| {
            if l < active {
                responses[j_base + l].as_slice()
            } else {
                responses[j_base].as_slice()
            }
        });
        let band_in: [i32; BATCH] = std::array::from_fn(|l| {
            if l < active {
                guard_band(c, j_base + l, stride)
            } else {
                0
            }
        });

        input_buf.load_polys(&c_batch, &z_batch);

        let mut row_base = 0;
        while row_base < rows {
            key.phase_rows4_batch8_inplace(layer_idx, row_base, input_buf, phase4_buf);
            for r in 0..4 {
                let row = row_base + r;
                let (a, elem) = (row / rank, row % rank);
                for l in 0..active {
                    let phase = &phase4_buf[r][l];
                    if CHECK_GUARD {
                        let band = band_in[l];
                        for n in 0..DEGREE {
                            guard.keeps_from_ends(
                                (phase[n] & (SCALE as i64 - 1)) as i32,
                                band,
                                SCALE,
                            );
                        }
                    }
                    let j = j_base + l;
                    for d in 0..radix {
                        let dst = &mut children[j + d * stride][elem];
                        for run in 0..runs {
                            let src_off = run * period + d * stride;
                            let dst_off = run * period + a * stride;
                            for k in 0..stride {
                                dst[dst_off + k] = (phase[src_off + k] >> SCALE_BITS) as i32;
                            }
                        }
                    }
                }
            }
            row_base += 4;
        }

        if CHECK_GUARD {
            for l in 0..active {
                let j = j_base + l;
                for d in 0..radix {
                    let child_idx = j + d * stride;
                    let band_out = guard_band(c, child_idx, period);
                    for elem in 0..rank {
                        for n in 0..DEGREE {
                            guard.keeps_from_ends(
                                children[child_idx][elem][n],
                                band_out,
                                MAX_QUOTIENT,
                            );
                        }
                    }
                }
            }
        }

        j_base += BATCH;
    }

    children
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::PRIME;

    #[test]
    fn the_quotient_can_equal_p() {
        let rounded = round::<true>(&[PRIME - 1; DEGREE], 0, &mut RangeChecks::new());
        assert_eq!(rounded, [MAX_QUOTIENT; DEGREE]);
    }

    #[test]
    fn the_guard_on_rounding_reads_each_place_up_to_its_band() {
        let scale = 1 << SCALE_BITS;
        for place in [0, DEGREE / 2, DEGREE - 1] {
            for (low, passes) in [(2, false), (3, true), (scale - 4, true), (scale - 3, false)] {
                let (mut phase, mut guard) = ([scale / 2; DEGREE], RangeChecks::new());
                phase[place] = 5 * scale + low;
                round::<true>(&phase, 3, &mut guard);
                assert_eq!(guard.passed().declassify(), passes);
            }
        }
    }

    #[test]
    fn the_guard_on_quotients_reads_each_place_up_to_its_band() {
        let layer = FAN_LAYERS[0];
        let rows = layer.radix * RANKS[layer.number];
        let rank = RANKS[layer.number];
        for (row, place) in [(0, 0), (rows - 1, DEGREE - layer.radix)] {
            for (x, passes) in [
                (2, false),
                (3, true),
                (MAX_QUOTIENT - 4, true),
                (MAX_QUOTIENT - 3, false),
            ] {
                let (mut rounded, mut guard) = (vec![[100; DEGREE]; rows], RangeChecks::new());
                rounded[row][place] = x;
                for elem in 0..rank {
                    let mut element = [0; DEGREE];
                    for a in 0..layer.radix {
                        layer.copy_part(&rounded[a * rank + elem], 0, &mut element, a);
                    }
                    for n in 0..DEGREE {
                        guard.keeps_from_ends(element[n], 3, MAX_QUOTIENT);
                    }
                }
                assert_eq!(guard.passed().declassify(), passes);
            }
        }
    }
}
