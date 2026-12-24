//! Stretch: layers 1 and 2 turn a response for s₀ into one for the longer secret s₂.
//!
//! These layers have small moduli, so their noise often crosses a rounding boundary. The prover
//! therefore masks every rounding, and sends hints with which the verifier gets the same results.

use super::Response;
use crate::keys::PublicKey;
use crate::params::{RANKS, STRETCH_LAYERS, StretchLayer};
use crate::ring::{self, DEGREE, Poly};

/// A rounding that is this many hint steps from a boundary has no hint.
pub const HINT_BUCKETS: usize = 32;

/// A form of Cut(u, W), which is ⌊u/W⌋ as moved by a mask or by a hint.
pub trait Cut {
    /// Rounds a whole vector, at W = 2^`width_bits`, after `call` earlier calls in this layer.
    fn cut(&mut self, layer: StretchLayer, call: usize, width_bits: u32, u: &[Poly]) -> Vec<Poly>;
}

/// The verifier's form, on one coefficient. A hint moves the result across the nearer boundary.
pub fn with_hint(u: i32, width_bits: u32, hint: i32) -> i32 {
    let width = 1 << width_bits;
    if u & (width - 1) < width / 2 {
        (u >> width_bits) - hint
    } else {
        (u >> width_bits) + hint
    }
}

/// The table under which the hint is coded. There is no hint from [`HINT_BUCKETS`] on.
pub fn bucket(u: i32, width_bits: u32, hint_step: i32) -> usize {
    let last = (1 << width_bits) - 1;
    let below = u & last;
    let above = last - below;
    let distance = if below < above { below } else { above };
    (distance / hint_step) as usize
}

/// Stretch(c, z). This takes constant time if `form` does.
pub fn stretch<C: Cut>(key: &PublicKey, response: &Response, form: &mut C) -> Vec<Poly> {
    let z = stretch_layer(key, STRETCH_LAYERS[0], &response.c, &response.z, form);
    stretch_layer(key, STRETCH_LAYERS[1], &response.c, &z, form)
}

fn stretch_layer<C: Cut>(
    key: &PublicKey,
    layer: StretchLayer,
    c: &Poly,
    z: &[Poly],
    form: &mut C,
) -> Vec<Poly> {
    let rank = RANKS[layer.number];

    // Block d holds the new response at the scale qᵢ/Bᵈ. Once the digits already found are taken
    // away, its leading digit is digit d of the response, counting from the least significant.
    let phase = key.phase(layer.number - 1, *c, z);
    let mut y = vec![[0; DEGREE]; rank];
    for found in 0..layer.digits {
        let scale = 1i64 << (layer.modulus_bits - (found + 1) * layer.base_bits);
        let mut u = vec![[0; DEGREE]; rank];
        for k in 0..rank * DEGREE {
            let (i, n) = (k / DEGREE, k % DEGREE);
            let phi = ring::centre(phase[found as usize * rank + i][n]);
            u[i][n] = ((phi - y[i][n] as i64 * scale) & ((1 << layer.modulus_bits) - 1)) as i32;
        }
        let rounded = form.cut(
            layer,
            found as usize,
            layer.modulus_bits - layer.base_bits,
            &u,
        );
        let place = 1 << (found * layer.base_bits);
        for k in 0..rank * DEGREE {
            let (i, n) = (k / DEGREE, k % DEGREE);
            y[i][n] += (rounded[i][n] & ((1 << layer.base_bits) - 1)) * place;
        }
    }

    // That is a response modulo B^ℓ. One more rounding lifts it to the integers.
    let width_bits = layer.digits * layer.base_bits;
    let rounded = form.cut(layer, layer.digits as usize, width_bits, &y);
    for k in 0..rank * DEGREE {
        let (i, n) = (k / DEGREE, k % DEGREE);
        y[i][n] -= rounded[i][n] * (1 << width_bits);
    }
    y
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_hint_moves_towards_the_nearer_end() {
        for (low, step, distance) in [(0, -1, 0), (7, -1, 7), (8, 1, 7), (15, 1, 0)] {
            assert_eq!(with_hint(5 * 16 + low, 4, 0), 5);
            assert_eq!(with_hint(5 * 16 + low, 4, 1), 5 + step);
            assert_eq!(bucket(5 * 16 + low, 4, 1), distance);
        }
    }
}
