//! Proofs and their verification (SPEC.md §6).

use crate::claim::Claim;
use crate::coder::{Decoder, hint_table};
use crate::error::Error;
use crate::expand::{
    Cut, ExpandScratch, HINT_BUCKETS, Response, bucket, challenge_direct, stretch, with_hint,
};
use crate::function::{HashedInput, Output};
use crate::keys::PublicKey;
use crate::params::{BODY_BYTES, C_BOUND, MAX_CLAIM_BYTES, RANKS, StretchLayer, TESTS, Z_BOUND};
use crate::ring::{DEGREE, Poly};
use crate::tables::{C_TABLE, Z_TABLE};

/// A proof of one output, which takes 886 bytes on average.
///
/// It is a *body* of 852 bytes, which codes the response and its hints, followed by a *claim* of
/// varying length. The encoding does not delimit itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub(crate) body: [u8; BODY_BYTES],
    pub(crate) claim: Claim,
}

impl Proof {
    /// The length of the longest proof, which is 951 bytes.
    pub const MAX_BYTES: usize = BODY_BYTES + MAX_CLAIM_BYTES;

    /// Parses a proof. This is step 2 of Verify (SPEC.md §6).
    ///
    /// # Errors
    ///
    /// [`Error::ProofLength`] or [`Error::UnclearClaim`]. The body can be decoded only under a key,
    /// so it is left for [`PublicKey::verify`] to check.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() < BODY_BYTES {
            return Err(Error::ProofLength);
        }
        let mut body = [0; BODY_BYTES];
        body.copy_from_slice(&bytes[..BODY_BYTES]);
        match Claim::from_bytes(&bytes[BODY_BYTES..]) {
            Ok(claim) => Ok(Self { body, claim }),
            Err(error) => Err(error),
        }
    }

    /// The proof's encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = self.body.to_vec();
        bytes.extend_from_slice(self.claim.as_bytes());
        bytes
    }
}

impl PublicKey {
    /// Checks a proof, and returns the output that it proves. These are steps 3 to 6 of Verify
    /// (SPEC.md §6).
    ///
    /// # Errors
    ///
    /// [`Error::BodyEncoding`] or [`Error::ChallengeMismatch`], if the proof is not valid for this
    /// key and input.
    pub fn verify(&self, input: &[u8], proof: &Proof) -> Result<Output, Error> {
        let (response, stretched, exhausted) = decode(self, &proof.body);
        if !exhausted {
            return Err(Error::BodyEncoding);
        }
        let input = HashedInput::new(self, input);
        let mut scratch = ExpandScratch::new();
        let ch = challenge_direct(
            self,
            &input,
            &proof.claim,
            &response.c,
            stretched,
            &mut scratch,
        );
        if !ch.is_answered_by(&response.c) {
            return Err(Error::ChallengeMismatch);
        }
        Ok(input.output(proof.claim.centres()))
    }
}

/// Reads a response, and stretches it. The two go together because Stretch decides which hints
/// there are to read. The flag says whether the body ended there.
///
/// There is no norm test. Uniqueness rests on the body's fixed length, and on the table for c having
/// no symbol beyond ±8.
pub(crate) fn decode(key: &PublicKey, body: &[u8; BODY_BYTES]) -> (Response, Vec<Poly>, bool) {
    let mut decoder = Decoder::new(body);
    let mut c = [0; DEGREE];
    for j in 0..TESTS {
        c[j] = decoder.read(&C_TABLE) as i32 - C_BOUND;
    }
    let mut z = vec![[0; DEGREE]; RANKS[0]];
    for k in 0..RANKS[0] * DEGREE {
        let x = decoder.read(&Z_TABLE) as i32 - Z_BOUND;
        z[k / DEGREE][k % DEGREE] = x;
    }
    let response = Response { c, z };
    let stretched = stretch(key, &response, &mut decoder);
    (response, stretched, decoder.is_exhausted())
}

/// The verifier's form, which reads the hints.
impl Cut for Decoder {
    fn cut(&mut self, layer: StretchLayer, _call: usize, width_bits: u32, u: &[Poly]) -> Vec<Poly> {
        let mut result = vec![[0; DEGREE]; u.len()];
        for k in 0..u.len() * DEGREE {
            let x = u[k / DEGREE][k % DEGREE];
            let bucket = bucket(x, width_bits, layer.hint_step);
            let hint = if bucket < HINT_BUCKETS {
                self.read(&hint_table(bucket)) as i32
            } else {
                0
            };
            result[k / DEGREE][k % DEGREE] = with_hint(x, width_bits, hint);
        }
        result
    }
}
