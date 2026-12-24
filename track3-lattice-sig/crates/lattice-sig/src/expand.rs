//! Expansion of one short response into the first message of 128 Schnorr-like tests (SPEC.md §5).
//!
//! ```text
//!          Stretch              Fan                     tests
//! (c, z) ──────────▶ z for s₂ ───────▶ 128 z_j for k ──────────▶ first message ──▶ challenge
//! for s₀   layers 1, 2        layers 3 to 6          layer 7 and b
//! ```
//!
//! The prover expands its masks to get the challenge, and the verifier expands the response to get
//! the same challenge again. Stretch and Fan are only decompression: uniqueness holds whatever
//! they compute.

mod fan;
mod message;
mod stretch;

#[cfg(test)]
pub use fan::fan;
pub use message::{Challenge, ExpandScratch, challenge_direct, guard_check};
#[cfg(test)]
pub use message::{challenge, first_message};
pub use stretch::{Cut, HINT_BUCKETS, bucket, stretch, with_hint};

use crate::ring::Poly;

/// A response for s₀. An honest one has z = y + c·s₀, where y is a mask.
#[derive(Clone)]
pub struct Response {
    /// Has degree below T. The hash fixes only the parities of its coefficients.
    pub c: Poly,
    pub z: Vec<Poly>,
}
