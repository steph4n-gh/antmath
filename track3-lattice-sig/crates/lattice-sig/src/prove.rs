//! The prover (SPEC.md §7).
//!
//! It draws a Gaussian state whose c is even, and expands that to get the challenge. It then *walks*
//! to a state whose c has the challenge's parities, by steps that leave the first message unchanged.
//! The end of the walk is independent of the key, and its response is the proof.

pub mod gauss;
mod state;
mod walk;

pub use state::{Masks, Movement, State};

use vrf_primitives::secret::{erase, erase_bytes};

use crate::claim::Claim;
use crate::coder::{Encoder, hint_table};
use crate::ct::{Choice, RangeChecks};
use crate::error::Error;
use crate::expand::{
    Cut, ExpandScratch, HINT_BUCKETS, Response, bucket, challenge_direct, guard_check, stretch,
    with_hint,
};
use crate::function::HashedInput;
use crate::hash::{self, Stream};
use crate::keys::{PublicKey, SecretKey};
use crate::params::{BODY_BYTES, C_BOUND, MAX_ATTEMPTS, RANKS, StretchLayer, TESTS, Z_BOUND};
use crate::ring::{DEGREE, Poly};
use crate::tables::{C_TABLE, Z_TABLE};
use crate::verify::Proof;
use state::{ATTEMPT_COINS, DRAW_COINS};

struct ZeroizeSeed([u8; 66]);
impl Drop for ZeroizeSeed {
    fn drop(&mut self) {
        erase(&mut self.0);
    }
}

struct ZeroizeBuf(Vec<u8>);
impl Drop for ZeroizeBuf {
    fn drop(&mut self) {
        erase_bytes(&mut self.0);
    }
}

/// The step at which an attempt was dropped, which is all that its timing may show.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dropped {
    Walk,
    Bound,
    Guard,
    Code,
}

impl SecretKey {
    /// Proves the output for an input. This is Prove (SPEC.md §7).
    ///
    /// The `randomness` should be fresh, although zeros are safe if there are no faults. It affects
    /// the proof and never the output.
    ///
    /// The running time varies, because a proof takes three attempts on average. It also depends on
    /// the finished proof, and so on the output. Use [`evaluate`](Self::evaluate) for an output that
    /// must stay secret.
    ///
    /// # Errors
    ///
    /// [`Error::ProvingFailed`], with probability below 2⁻¹³².
    #[inline(never)]
    pub fn prove(&self, input: &[u8], randomness: &[u8; 32]) -> Result<Proof, Error> {
        vrf_primitives::set_flags!();
        self.prove_observed(input, randomness, &mut Vec::new())
    }

    /// Prove, listing the dropped attempts as the test vectors do.
    pub(crate) fn prove_observed(
        &self,
        input: &[u8],
        randomness: &[u8; 32],
        dropped: &mut Vec<Dropped>,
    ) -> Result<Proof, Error> {
        let key = self.public_key();
        let input = HashedInput::new(key, input);
        let claim = match Claim::shortest(&input.dot(&self.k)) {
            Some(claim) => claim,
            None => return Err(Error::ProvingFailed),
        };
        // Allocate coin and expansion scratch buffers BEFORE copying secret seed material onto the
        // stack so an OOM abort during buffer setup never leaves `self.seed` stranded on the stack.
        let mut coin_buf = ZeroizeBuf(vec![0u8; ATTEMPT_COINS * 16]);
        let mut scratch = ExpandScratch::new();

        let mut seed = ZeroizeSeed([0; 66]);
        seed.0[..32].copy_from_slice(&self.seed);
        seed.0[32..64].copy_from_slice(randomness);

        for counter in 0..MAX_ATTEMPTS {
            seed.0[64..].copy_from_slice(&counter.to_le_bytes());
            let mut coins = input.hash.stream(hash::COINS, &seed.0);
            match attempt(
                key,
                &input,
                &claim,
                &self.movement,
                &mut coins,
                &mut coin_buf.0,
                &mut scratch,
            ) {
                Ok(body) => return Ok(Proof { body, claim }),
                Err(step) => dropped.push(step),
            }
        }
        Err(Error::ProvingFailed)
    }
}

/// One attempt, with its steps numbered as in SPEC.md §7.
fn attempt(
    key: &PublicKey,
    input: &HashedInput,
    claim: &Claim,
    movement: &Movement,
    coins: &mut Stream,
    coin_buf: &mut [u8],
    scratch: &mut ExpandScratch,
) -> Result<[u8; BODY_BYTES], Dropped> {
    // 1. Draw (bulk-squeeze all attempt coins in one fast SHAKE call).
    coins.fill(coin_buf);
    let mut state = State::draw_from_bytes(&coin_buf[..DRAW_COINS * 16]);

    // 2. Commit (streams binding cells directly into the challenge sponge, skips guard checks).
    let stretched = stretch(key, &state.response, &mut state.masks);
    let challenge = challenge_direct(key, input, claim, &state.response.c, stretched, scratch);

    // 3. Walk.
    if !walk::walk(
        &mut state,
        movement,
        &challenge,
        &coin_buf[DRAW_COINS * 16..],
    )
    .declassify()
    {
        return Err(Dropped::Walk);
    }

    // 4. Bound.
    if !is_bounded(&state.response).declassify() {
        return Err(Dropped::Bound);
    }

    // 5. Guard (guard-only pass: zero message formatting or hashing!).
    let stretched = stretch(key, &state.response, &mut state.masks);
    if !guard_check(key, input, claim, &state.response.c, stretched, scratch).declassify() {
        return Err(Dropped::Guard);
    }

    // 6. Code. From here on, the state is public (SPEC.md §7: "a state that has passed the guard").
    #[cfg(feature = "ct-valgrind")]
    {
        crate::valgrind_ct::declassify_slice(&mut state.response.c);
        for p in &mut state.response.z {
            crate::valgrind_ct::declassify_slice(p);
        }
        for p in &mut state.masks.0[0] {
            crate::valgrind_ct::declassify_slice(p);
        }
        for p in &mut state.masks.0[1] {
            crate::valgrind_ct::declassify_slice(p);
        }
    }
    match encode(key, state) {
        Some(body) => Ok(body),
        None => Err(Dropped::Code),
    }
}

#[cfg(feature = "ct-valgrind")]
pub(crate) fn walk_for_audit(
    state: &mut State,
    movement: &Movement,
    challenge: &crate::expand::Challenge,
    coin_bytes: &[u8],
) -> Choice {
    walk::walk(state, movement, challenge, coin_bytes)
}

#[cfg(feature = "ct-valgrind")]
pub(crate) fn is_bounded_for_audit(response: &Response) -> Choice {
    is_bounded(response)
}

fn is_bounded(response: &Response) -> Choice {
    let mut checks = RangeChecks::new();
    for n in 0..DEGREE {
        checks.within(response.c[n], -C_BOUND, C_BOUND);
    }
    for k in 0..RANKS[0] * DEGREE {
        checks.within(response.z[k / DEGREE][k % DEGREE], -Z_BOUND, Z_BOUND);
    }
    checks.passed()
}

/// The prover's form, in constant time.
impl Cut for Masks {
    fn cut(&mut self, layer: StretchLayer, call: usize, width_bits: u32, u: &[Poly]) -> Vec<Poly> {
        let mut result = vec![[0; DEGREE]; u.len()];
        for k in 0..u.len() * DEGREE {
            let (i, n) = (k / DEGREE, k % DEGREE);
            result[i][n] =
                (u[i][n] - self.0[layer.number - 1][call * u.len() + i][n]) >> width_bits;
        }
        result
    }
}

/// The prover's form, which also writes the hints that make the two forms agree.
struct Hinting<'a> {
    masks: &'a mut Masks,
    encoder: Encoder,
    hints_suffice: bool,
}

impl Cut for Hinting<'_> {
    fn cut(&mut self, layer: StretchLayer, call: usize, width_bits: u32, u: &[Poly]) -> Vec<Poly> {
        let result = self.masks.cut(layer, call, width_bits, u);
        for k in 0..u.len() * DEGREE {
            let (x, wanted) = (u[k / DEGREE][k % DEGREE], result[k / DEGREE][k % DEGREE]);
            let bucket = bucket(x, width_bits, layer.hint_step);
            let mut hint = 0;
            if bucket < HINT_BUCKETS {
                if wanted != with_hint(x, width_bits, 0) {
                    hint = 1;
                }
                self.encoder.write(&hint_table(bucket), hint as usize);
            }
            self.hints_suffice &= with_hint(x, width_bits, hint) == wanted;
        }
        result
    }
}

/// Codes a bounded response, and the hints that stand in for its masks. This fails if the result is
/// too long, or if a mask moved a rounding further than a hint can.
fn encode(key: &PublicKey, mut state: State) -> Option<[u8; BODY_BYTES]> {
    let mut encoder = Encoder::new();
    for j in 0..TESTS {
        encoder.write(&C_TABLE, (state.response.c[j] + C_BOUND) as usize);
    }
    for k in 0..RANKS[0] * DEGREE {
        encoder.write(
            &Z_TABLE,
            (state.response.z[k / DEGREE][k % DEGREE] + Z_BOUND) as usize,
        );
    }
    let mut form = Hinting {
        masks: &mut state.masks,
        encoder,
        hints_suffice: true,
    };
    stretch(key, &state.response, &mut form);
    if form.hints_suffice {
        form.encoder.finish()
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;

    #[test]
    fn the_bounds_are_inclusive() {
        let zero = Response {
            c: [0; DEGREE],
            z: vec![[0; DEGREE]; RANKS[0]],
        };
        for sign in [-1, 1] {
            for place in [0, DEGREE - 1] {
                for (excess, bounded) in [(0, true), (1, false)] {
                    let mut response = zero.clone();
                    response.c[place / 2] = sign * (8 + excess);
                    assert_eq!(is_bounded(&response).declassify(), bounded);

                    for element in 0..RANKS[0] {
                        let mut response = zero.clone();
                        response.z[element][place] = sign * (190 + excess);
                        assert_eq!(is_bounded(&response).declassify(), bounded);
                    }
                }
            }
        }
    }

    /// An attempt can fail this way, but none of the test vectors isolates it.
    #[test]
    fn a_mask_beyond_any_hint_is_not_encoded() {
        let secret = SecretKey::from_seed(&[0; 32]);
        let mut state = State::draw(&mut xof(0, &[]));
        state.response.z.as_flattened_mut().fill(0);
        state
            .masks
            .0
            .iter_mut()
            .for_each(|masks| masks.as_flattened_mut().fill(0));
        assert!(encode(secret.public_key(), state.clone()).is_some());

        state.masks.0[0][0][0] = 1 << 14;
        assert!(encode(secret.public_key(), state).is_none());
    }
}
