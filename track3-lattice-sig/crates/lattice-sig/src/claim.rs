//! The claim (SPEC.md §4).
//!
//! A claim is the leading places of each scalar of the value. The tests show only that it is within
//! G units of the truth, so it must be *clear*: everything that close must give the same output.
//! The prover sends the shortest clear claim. That is what keeps the value's low places hidden, and
//! lets the function do without noise.

use crate::error::Error;
use crate::function::{Value, scale_to_digits};
use crate::pack::{pack, unpack};
use crate::params::{MAX_CLAIM_BYTES, SCALARS, SLACK_BITS, VALUE_BITS};
use crate::u256::U256;

/// A claim that has an allowed length and is clear.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    bytes: Vec<u8>,
    centres: Value,
}

/// P, the number of places of each scalar in a claim of `length` bytes.
fn places(length: usize) -> usize {
    8 * length / SCALARS
}

/// The centre that scalar `i` of a claim stands for.
fn centre(bytes: &[u8], i: usize) -> U256 {
    let places = places(bytes.len());
    let mut leading = U256::ZERO;
    for k in 0..places {
        let bit = unpack(bytes, (i + 1) * places - 1 - k, 1);
        leading = (leading << 1) + U256::from(bit);
    }
    ((leading << 1) + U256::ONE) << (VALUE_BITS - places as u32 - 1)
}

/// The claim of `length` bytes that holds the leading places of a value.
fn prefix(value: &Value, length: usize) -> Vec<u8> {
    let places = places(length);
    let mut bits = Vec::new();
    for k in 0..SCALARS * places {
        let place = VALUE_BITS - (places - k % places) as u32;
        bits.push(value[k / places].bits(place, 1) as i64);
    }
    let mut bytes = Vec::new();
    pack(&mut bytes, &bits, 1);
    bytes
}

impl Claim {
    /// Step 2 of Verify (SPEC.md §6).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.is_empty() || bytes.len() > MAX_CLAIM_BYTES {
            return Err(Error::ProofLength);
        }
        // If v − G·U is negative then it wraps modulo 2²⁵⁶, and the two sides differ as they should.
        let slack = U256::ONE << (VALUE_BITS - places(bytes.len()) as u32 + SLACK_BITS);
        let mut centres = [U256::ZERO; SCALARS];
        for i in 0..SCALARS {
            let v = centre(bytes, i);
            if scale_to_digits(v - slack) != scale_to_digits(v + slack) {
                return Err(Error::UnclearClaim);
            }
            centres[i] = v;
        }
        Ok(Self {
            bytes: bytes.to_vec(),
            centres,
        })
    }

    /// The shortest clear claim of a secret value.
    ///
    /// The search branches on shorter claims, which is safe because they are part of the result.
    pub fn shortest(value: &Value) -> Option<Self> {
        for length in 1..MAX_CLAIM_BYTES + 1 {
            #[cfg_attr(not(feature = "ct-valgrind"), allow(unused_mut))]
            let mut pref = prefix(value, length);
            #[cfg(feature = "ct-valgrind")]
            crate::valgrind_ct::declassify_slice(&mut pref);
            if let Ok(claim) = Self::from_bytes(&pref) {
                return Some(claim);
            }
        }
        None
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// v, the midpoints of the intervals that the claim stands for.
    pub fn centres(&self) -> &Value {
        &self.centres
    }

    /// log₂ U, where U is the length of those intervals.
    pub fn unit_bits(&self) -> u32 {
        VALUE_BITS - places(self.bytes.len()) as u32
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_on_a_boundary_has_no_claim() {
        let below_zero = (U256::ZERO - U256::ONE).truncate(VALUE_BITS);
        assert_eq!(Claim::shortest(&[U256::ZERO; SCALARS]), None);
        assert_eq!(Claim::shortest(&[below_zero; SCALARS]), None);
    }

    #[test]
    fn a_value_just_clear_of_a_boundary_needs_the_longest_claim() {
        // The longest claim has U = 4, so the least centre above G·U is that of the value 4G.
        let least = U256::ONE << (SLACK_BITS + 2);
        let claim = Claim::shortest(&[least; SCALARS]).unwrap();
        assert_eq!(claim.as_bytes().len(), MAX_CLAIM_BYTES);
        assert_eq!(
            Claim::shortest(&[least, least, least, least - U256::ONE]),
            None
        );
    }
}
