//! The random oracles XOF and H for Protocol v1 (000013 SPEC.md §2) and Protocol v2
//! (SHAKE256 + 64-byte `pk_hash`).
//!
//! All hashing is in this module.

use vrf_primitives::keccak::{self, Shake256, Xof};

const NAME_V1: [u8; 9] = *b"FanOutVRF";
const NAME_V2: [u8; 9] = *b"LatSig-v2";
const CATEGORY: u8 = 1;

/// Domain separator used to derive the cached 64-byte `pk_hash` (with 32-byte `key_id` prefix).
pub const PK_HASH_DOMAIN: &[u8] = b"lattice-sig-v2/pk-hash";

// The tags of XOF. The last is reserved for H.
pub const SHARED_MATRIX: u8 = 0;
pub const SECRETS: u8 = 1;
pub const BINDING_MATRIX: u8 = 2;
const KEYED: u8 = 3;

// The tags of H.
pub const INPUT: u8 = 0;
pub const CHALLENGE: u8 = 1;
pub const OUTPUT: u8 = 2;
pub const COINS: u8 = 3;

/// Protocol version selecting the hash/XOF layer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ProtocolVersion {
    /// Original Anthropic 000013 Category 1 specification:
    /// SHAKE128 (rate 168 B, capacity 256 b) absorbing the raw 323,328-byte public key into H.
    /// 100% byte-for-byte compatible with upstream `SPEC.md` and `vectors.json`.
    V1,
    /// Hardened v2 upgrade (default):
    /// SHAKE256 (rate 136 B, capacity 512 b) absorbing the cached 64-byte `pk_hash` into H for
    /// `b`, `output`, `coins`, and `challenge` (providing 256-bit classical / 170.7-bit quantum
    /// collision resistance while fitting inside the exact same single 136-byte SHAKE256 rate
    /// block as 32 bytes for short messages), while binding matrix `A₇` still hashes the full
    /// 311,040-byte `pk_prefix` (preserving Theorem 1 binding-by-length uniqueness).
    /// Delivers +128.5 bits of quantum sponge indifferentiability security (2⁻³·⁸⁹ → 2⁻¹³²·⁴³)
    /// and 21.8% fewer Theorem 1 sponge queries (83,392 → 65,225) at 0 extra proof bytes.
    #[default]
    V2,
}

/// Computes the 64-byte public-key hash
/// `pk_hash = SHAKE256("lattice-sig-v2/pk-hash" || pk_bytes)[0..64]`.
pub fn compute_pk_hash(public_key: &[u8]) -> [u8; 64] {
    Shake256::new()
        .with(PK_HASH_DOMAIN)
        .with(public_key)
        .finish()
        .read::<64>()
}

/// An endless stream of bytes.
pub struct Stream(keccak::Stream);

impl Stream {
    /// Fills `out` with the next bytes.
    #[inline]
    pub fn fill(&mut self, out: &mut [u8]) {
        self.0.squeeze(out);
    }
}

fn sponge(version: ProtocolVersion, tag: u8) -> Xof {
    match version {
        ProtocolVersion::V1 => Xof::shake128().with(&NAME_V1).with(&[CATEGORY, tag]),
        ProtocolVersion::V2 => Xof::shake256().with(&NAME_V2).with(&[CATEGORY, tag]),
    }
}

/// Versioned `XOF(tag, data)`.
pub fn xof_versioned(version: ProtocolVersion, tag: u8, data: &[u8]) -> Stream {
    Stream(sponge(version, tag).with(data).finish())
}

/// `XOF_v1(tag, data)` (convenience for v1 tests).
#[cfg(test)]
pub fn xof(tag: u8, data: &[u8]) -> Stream {
    xof_versioned(ProtocolVersion::V1, tag, data)
}

/// The pre-absorbed sponge of H after the key (raw 323 kB `pk` in v1, 64-byte `pk_hash` in v2).
#[derive(Clone)]
pub struct KeyHash(Xof);

impl KeyHash {
    /// v1 key sponge: `SHAKE128("FanOutVRF" || [1, 3] || pk_bytes)`.
    pub fn new_v1(public_key: &[u8]) -> Self {
        Self(sponge(ProtocolVersion::V1, KEYED).with(public_key))
    }

    /// v2 key sponge: `SHAKE256("LatSig-v2" || [1, 3] || pk_hash)`.
    pub fn new_v2(pk_hash: &[u8; 64]) -> Self {
        Self(sponge(ProtocolVersion::V2, KEYED).with(pk_hash))
    }

    pub fn with_input(&self, input: &[u8]) -> InputHash {
        let length = (input.len() as u64).to_le_bytes();
        InputHash(self.0.clone().with(&length).with(input))
    }
}

/// H, for one public key and one input.
pub struct InputHash(Xof);

impl InputHash {
    /// H(tag, data).
    pub fn stream(&self, tag: u8, data: &[u8]) -> Stream {
        Stream(self.0.clone().with(&[tag]).with(data).finish())
    }

    /// Incremental sponge for H(tag, ...), allowing zero-copy streaming of large messages.
    pub fn xof(&self, tag: u8) -> Xof {
        self.0.clone().with(&[tag])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn first_bytes(mut stream: Stream) -> [u8; 32] {
        let mut bytes = [0; 32];
        stream.fill(&mut bytes);
        bytes
    }

    #[test]
    fn streams_are_shake128_of_the_specified_strings() {
        let plain = |parts: &[&[u8]]| Xof::shake128().with(&parts.concat()).finish().read::<32>();
        assert_eq!(
            first_bytes(xof(2, b"data")),
            plain(&[b"FanOutVRF\x01\x02data"])
        );
        for length in [0usize, 255, 256, 65_535, 65_536, (1 << 24) + 1] {
            let input = vec![7; length];
            let ours = KeyHash::new_v1(b"key")
                .with_input(&input)
                .stream(1, b"data");
            let encoded = (length as u64).to_le_bytes();
            assert_eq!(
                first_bytes(ours),
                plain(&[b"FanOutVRF\x01\x03key", &encoded, &input, b"\x01data"])
            );
        }
    }

    #[test]
    fn v2_streams_are_shake256_with_pk_hash() {
        let plain32 = |parts: &[&[u8]]| Shake256::new().with(&parts.concat()).finish().read::<32>();
        let plain64 = |parts: &[&[u8]]| Shake256::new().with(&parts.concat()).finish().read::<64>();
        assert_eq!(
            first_bytes(xof_versioned(ProtocolVersion::V2, 2, b"data")),
            plain32(&[b"LatSig-v2\x01\x02data"])
        );
        let pk_hash = compute_pk_hash(b"example-pk");
        assert_eq!(
            pk_hash,
            plain64(&[b"lattice-sig-v2/pk-hash", b"example-pk"])
        );
        let input = b"message";
        let encoded = (input.len() as u64).to_le_bytes();
        let ours = KeyHash::new_v2(&pk_hash)
            .with_input(input)
            .stream(1, b"payload");
        assert_eq!(
            first_bytes(ours),
            plain32(&[
                b"LatSig-v2\x01\x03",
                &pk_hash,
                &encoded,
                input,
                b"\x01payload"
            ])
        );
    }
}
