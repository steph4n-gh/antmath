//! The space in which the prover walks.

use vrf_primitives::secret::erase;

use super::gauss::{SplitTails, sample_slice};
use crate::expand::Response;
use crate::hash::Stream;
use crate::keys::Secrets;
use crate::params::{KAPPA, RANKS, STRETCH_LAYERS, StretchLayer, TESTS};
use crate::ring::{DEGREE, Poly};
use crate::tables::{C_TAILS, Z_TAILS};

// Λᵢ = 1 + λᵢ² is the variance of a mask of layer i, in units of σ².
const LAMBDA_1: i64 = 26;
const LAMBDA_2: i64 = 101;
const _: () = assert!(STRETCH_LAYERS[0].mask_factor == 5 && STRETCH_LAYERS[1].mask_factor == 10);

/// The weights of the four parts in the inner product. Each is S divided by that part's variance,
/// where a state y is drawn with probability proportional to exp(−⟨y, y⟩/2S).
const WEIGHTS: [i64; 4] = [
    KAPPA as i64 * LAMBDA_1 * LAMBDA_2,
    LAMBDA_1 * LAMBDA_2,
    LAMBDA_2,
    LAMBDA_1,
];

/// Total Gaussian draws in `State::draw`:
/// 128 for `c`, 768 for `z`, `2 * 7168 = 14336` for `m1`, `2 * 11520 = 23040` for `m2` = 38,272.
pub const DRAW_COINS: usize = 38_272;
/// Total 16-byte coins consumed per attempt (draw + 128 walk steps).
pub const ATTEMPT_COINS: usize = DRAW_COINS + TESTS;

static C_SPLIT: SplitTails<{ C_TAILS.len() }> = SplitTails::new(&C_TAILS);
static Z_SPLIT: SplitTails<{ Z_TAILS.len() }> = SplitTails::new(&Z_TAILS);

/// A mask for each rounding in Stretch: m₁ and m₂.
#[derive(Clone)]
pub struct Masks(pub [Vec<Poly>; 2]);

/// (c, z, m₁, m₂): a response, and its masks.
///
/// Erased with volatile writes when dropped so aborted attempts do not leave secret masks on the
/// heap.
#[derive(Clone)]
pub struct State {
    pub response: Response,
    pub masks: Masks,
}

impl Drop for State {
    fn drop(&mut self) {
        erase(&mut self.response.c);
        erase(self.response.z.as_flattened_mut());
        erase(self.masks.0[0].as_flattened_mut());
        erase(self.masks.0[1].as_flattened_mut());
    }
}

/// Pre-extended secret move `V = (1, s₀, (e₁, s₁), (e₂, s₂))`.
///
/// Each polynomial `v` is stored as `[ -v[0..256], v[0..256] ]` (512 entries), so `X^j · v` is
/// simply the contiguous slice `&ext[256 - j .. 512 - j]`, eliminating all `multiply_by_x` copies
/// during `walk`. Also caches `norm = ⟨V, V⟩` and `decay(norm)`.
#[derive(Clone)]
pub struct Movement {
    pub c_ext: [i32; 2 * DEGREE],
    pub z_ext: Vec<[i32; 2 * DEGREE]>,
    pub m0_ext: Vec<[i32; 2 * DEGREE]>,
    pub m1_ext: Vec<[i32; 2 * DEGREE]>,
    pub norm: i64,
    pub decay_norm: u128,
}

fn extend_poly(p: &Poly) -> [i32; 2 * DEGREE] {
    let mut ext = [0i32; 2 * DEGREE];
    for n in 0..DEGREE {
        ext[n] = -p[n];
        ext[DEGREE + n] = p[n];
    }
    ext
}

fn extend_vec(v: &[Poly]) -> Vec<[i32; 2 * DEGREE]> {
    v.iter().map(extend_poly).collect()
}

fn concatenate(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    let mut both = Vec::with_capacity(a.len() + b.len());
    both.extend_from_slice(a);
    both.extend_from_slice(b);
    both
}

/// Inner product of `a` with `X^j · b_ext` (`b_ext` is ternary, so the sum fits 32 bits).
#[inline(always)]
fn inner_product_shifted(a: &[Poly], b_ext: &[[i32; 2 * DEGREE]], j: usize) -> i64 {
    let start = DEGREE - j;
    let mut sum = 0i32;
    for i in 0..a.len() {
        let ap = &a[i];
        let bp = &b_ext[i][start..start + DEGREE];
        for n in 0..DEGREE {
            sum += ap[n] * bp[n];
        }
    }
    sum as i64
}

#[inline(always)]
fn add_multiple_shifted(a: &mut [Poly], factor: i32, b_ext: &[[i32; 2 * DEGREE]], j: usize) {
    let start = DEGREE - j;
    for i in 0..a.len() {
        let ap = &mut a[i];
        let bp = &b_ext[i][start..start + DEGREE];
        for n in 0..DEGREE {
            ap[n] += factor * bp[n];
        }
    }
}

fn fill_masks(layer: StretchLayer, samples: &[i32]) -> Vec<Poly> {
    let rank = RANKS[layer.number] * (layer.digits as usize + 1);
    let mut masks = vec![[0; DEGREE]; rank];
    for k in 0..rank * DEGREE {
        masks[k / DEGREE][k % DEGREE] = samples[2 * k] + layer.mask_factor * samples[2 * k + 1];
    }
    masks
}

impl Movement {
    /// Builds the pre-extended move `V = (1, s₀, (e₁, s₁), (e₂, s₂))` and caches `⟨V, V⟩` and
    /// `decay(⟨V, V⟩)`.
    pub fn from_secrets(secrets: &Secrets) -> Self {
        let mut c = [0; DEGREE];
        c[0] = 1;
        let mut first = concatenate(&secrets.e[0], &secrets.s[1]);
        let mut second = concatenate(&secrets.e[1], &secrets.s[2]);
        let c_ext = extend_poly(&c);
        let z_ext = extend_vec(&secrets.s[0]);
        let m0_ext = extend_vec(&first);
        let m1_ext = extend_vec(&second);

        let sq_sum = |v: &[Poly]| -> i64 {
            let mut s = 0i32;
            for p in v {
                for &x in p {
                    s += x * x;
                }
            }
            s as i64
        };
        let norm = WEIGHTS[0]
            + WEIGHTS[1] * sq_sum(&secrets.s[0])
            + WEIGHTS[2] * sq_sum(&first)
            + WEIGHTS[3] * sq_sum(&second);
        erase(first.as_flattened_mut());
        erase(second.as_flattened_mut());
        let decay_norm = super::walk::decay_raw(norm);
        Self {
            c_ext,
            z_ext,
            m0_ext,
            m1_ext,
            norm,
            decay_norm,
        }
    }

    pub fn erase(&mut self) {
        erase(&mut self.c_ext);
        erase(self.z_ext.as_flattened_mut());
        erase(self.m0_ext.as_flattened_mut());
        erase(self.m1_ext.as_flattened_mut());
        erase(std::slice::from_mut(&mut self.norm));
        erase(std::slice::from_mut(&mut self.decay_norm));
    }
}

impl State {
    /// A Gaussian state whose c is even, drawn from a pre-squeezed buffer of `DRAW_COINS * 16`
    /// bytes using batched constant-time table scans.
    pub fn draw_from_bytes(coin_bytes: &[u8]) -> Self {
        debug_assert!(coin_bytes.len() >= DRAW_COINS * 16);

        let mut c_draws = [0i32; TESTS];
        sample_slice(&C_SPLIT, &coin_bytes[..TESTS * 16], &mut c_draws);
        let mut c = [0; DEGREE];
        for j in 0..TESTS {
            c[j] = 2 * c_draws[j];
        }

        let z_count = DRAW_COINS - TESTS;
        let mut z_draws = vec![0i32; z_count];
        sample_slice(
            &Z_SPLIT,
            &coin_bytes[TESTS * 16..DRAW_COINS * 16],
            &mut z_draws,
        );

        let z_elems = RANKS[0] * DEGREE;
        let mut z = vec![[0; DEGREE]; RANKS[0]];
        for k in 0..z_elems {
            z[k / DEGREE][k % DEGREE] = z_draws[k];
        }

        let m1_count = 2 * RANKS[1] * (STRETCH_LAYERS[0].digits as usize + 1) * DEGREE;
        let m2_count = 2 * RANKS[2] * (STRETCH_LAYERS[1].digits as usize + 1) * DEGREE;
        let first = fill_masks(STRETCH_LAYERS[0], &z_draws[z_elems..z_elems + m1_count]);
        let second = fill_masks(
            STRETCH_LAYERS[1],
            &z_draws[z_elems + m1_count..z_elems + m1_count + m2_count],
        );
        erase(&mut c_draws);
        erase(&mut z_draws);

        Self {
            response: Response { c, z },
            masks: Masks([first, second]),
        }
    }

    /// Draws from a `Stream` (kept for tests).
    #[cfg(test)]
    pub fn draw(coins: &mut Stream) -> Self {
        let mut buf = vec![0u8; DRAW_COINS * 16];
        coins.fill(&mut buf);
        Self::draw_from_bytes(&buf)
    }

    /// ⟨self, X^j · movement⟩.
    #[inline]
    pub fn inner_product_shifted(&self, movement: &Movement, j: usize) -> i64 {
        let start = DEGREE - j;
        let mut c_dot = 0i32;
        let c_slice = &movement.c_ext[start..start + DEGREE];
        for n in 0..DEGREE {
            c_dot += self.response.c[n] * c_slice[n];
        }
        WEIGHTS[0] * c_dot as i64
            + WEIGHTS[1] * inner_product_shifted(&self.response.z, &movement.z_ext, j)
            + WEIGHTS[2] * inner_product_shifted(&self.masks.0[0], &movement.m0_ext, j)
            + WEIGHTS[3] * inner_product_shifted(&self.masks.0[1], &movement.m1_ext, j)
    }

    /// `self += factor · X^j · movement`.
    #[inline]
    pub fn add_multiple_shifted(&mut self, factor: i32, movement: &Movement, j: usize) {
        let start = DEGREE - j;
        let c_slice = &movement.c_ext[start..start + DEGREE];
        for n in 0..DEGREE {
            self.response.c[n] += factor * c_slice[n];
        }
        add_multiple_shifted(&mut self.response.z, factor, &movement.z_ext, j);
        add_multiple_shifted(&mut self.masks.0[0], factor, &movement.m0_ext, j);
        add_multiple_shifted(&mut self.masks.0[1], factor, &movement.m1_ext, j);
    }
}

/// Kept to prevent unused import warning when `#[cfg(test)]` is off.
const _: fn(&mut Stream) = |_| {};
