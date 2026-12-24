//! Integration tests covering both Protocol v2 (default VRF + Unique-Output PQ Signature API)
//! and Protocol v1 (000013 compatibility) on honest, tampered, truncated, extended, cross-version,
//! and hostile inputs.

use std::collections::HashSet;
use std::sync::LazyLock;

use lattice_sig::{
    BACKEND, Error, Output, Proof, ProtocolVersion, PublicKey, SecretKey, Signature, SigningKey,
    VerifyingKey, compute_pk_hash, v1,
};

const INPUT: &[u8] = b"input";
const BODY_BYTES: usize = 852;

/// The offsets of t₁, …, t₇ in a public key.
const LAYER_OFFSETS: [usize; 7] = [0, 11_520, 34_560, 89_856, 145_152, 200_448, 311_040];
const PRIME: u64 = (1 << 48) - 5 * (1 << 27) + 1;

static SECRET_V2: LazyLock<SecretKey> = LazyLock::new(|| SecretKey::from_seed(&[1; 32]));
static PROOF_V2: LazyLock<Vec<u8>> =
    LazyLock::new(|| SECRET_V2.prove(INPUT, &[0; 32]).unwrap().to_bytes());

static SECRET_V1: LazyLock<SecretKey> = LazyLock::new(|| v1::secret_key_from_seed(&[1; 32]));
static PROOF_V1: LazyLock<Vec<u8>> =
    LazyLock::new(|| SECRET_V1.prove(INPUT, &[0; 32]).unwrap().to_bytes());

fn verify(key: &PublicKey, input: &[u8], proof: &[u8]) -> Result<Output, Error> {
    key.verify(input, &Proof::from_bytes(proof)?)
}

fn is_accepted_v2(proof: &[u8]) -> bool {
    verify(SECRET_V2.public_key(), INPUT, proof).is_ok()
}

fn is_accepted_v1(proof: &[u8]) -> bool {
    verify(SECRET_V1.public_key(), INPUT, proof).is_ok()
}

#[test]
fn randomness_changes_the_proof_but_not_the_output() {
    let other_v2 = SECRET_V2.prove(INPUT, &[1; 32]).unwrap().to_bytes();
    assert_ne!(other_v2, *PROOF_V2);
    for proof in [&other_v2, &*PROOF_V2] {
        assert_eq!(
            verify(SECRET_V2.public_key(), INPUT, proof),
            Ok(SECRET_V2.evaluate(INPUT))
        );
    }

    let other_v1 = SECRET_V1.prove(INPUT, &[1; 32]).unwrap().to_bytes();
    assert_ne!(other_v1, *PROOF_V1);
    for proof in [&other_v1, &*PROOF_V1] {
        assert_eq!(
            verify(SECRET_V1.public_key(), INPUT, proof),
            Ok(SECRET_V1.evaluate(INPUT))
        );
    }
}

#[test]
fn encodings_and_key_id_round_trip() {
    let key_v2 = SECRET_V2.public_key();
    let parsed_v2 = PublicKey::from_bytes(key_v2.as_bytes()).unwrap();
    assert_eq!(parsed_v2, *key_v2);
    assert_eq!(parsed_v2.version(), ProtocolVersion::V2);
    assert_eq!(parsed_v2.key_id(), key_v2.key_id());
    assert_eq!(parsed_v2.pk_hash(), key_v2.pk_hash());
    assert_eq!(*parsed_v2.pk_hash(), compute_pk_hash(key_v2.as_bytes()));
    assert_eq!(parsed_v2.key_id().as_slice(), &parsed_v2.pk_hash()[..32]);
    assert_eq!(Proof::from_bytes(&PROOF_V2).unwrap().to_bytes(), *PROOF_V2);

    let key_v1 = SECRET_V1.public_key();
    let parsed_v1 = v1::public_key_from_bytes(key_v1.as_bytes()).unwrap();
    assert_eq!(parsed_v1, *key_v1);
    assert_eq!(parsed_v1.version(), ProtocolVersion::V1);
    assert_eq!(Proof::from_bytes(&PROOF_V1).unwrap().to_bytes(), *PROOF_V1);

    // Same raw bytes parsed under different protocol versions are unequal.
    let v1_bytes_as_v2 = PublicKey::from_bytes(key_v1.as_bytes()).unwrap();
    assert_ne!(v1_bytes_as_v2, *key_v1);
}

#[test]
fn signing_key_and_verifying_key_unique_output_signature_api() {
    let sk = SigningKey::from_seed(&[0x33; 32]);
    let vk = VerifyingKey::from_bytes(sk.verifying_key().as_bytes()).unwrap();
    assert_eq!(sk.key_id(), vk.key_id());
    assert_eq!(VerifyingKey::BYTES, PublicKey::BYTES);
    assert_eq!(Signature::MAX_BYTES, Proof::MAX_BYTES);

    let msg = b"unique-output pq signature message";
    let sig_a = sk.sign(msg, &[0x11; 32]).unwrap();
    let sig_b = sk.sign(msg, &[0x22; 32]).unwrap();
    assert_ne!(sig_a.to_bytes(), sig_b.to_bytes());
    assert!(!sig_a.is_empty());
    assert!((BODY_BYTES + 1..=Signature::MAX_BYTES).contains(&sig_a.len()));

    let sig_a_rt = Signature::from_bytes(&sig_a.to_bytes()).unwrap();
    let out_a = vk.verify(msg, &sig_a_rt).unwrap();
    let out_b = vk.verify(msg, &sig_b).unwrap();
    assert_eq!(out_a, out_b);
    assert_eq!(out_a, sk.evaluate(msg));

    // Wrong message and wrong key fail cleanly.
    assert_eq!(
        vk.verify(b"other message", &sig_a_rt),
        Err(Error::ChallengeMismatch)
    );
    let other_vk = SigningKey::from_seed(&[0x44; 32]).verifying_key();
    assert!(other_vk.verify(msg, &sig_a_rt).is_err());
}

#[test]
fn keys_that_differ_in_one_byte_are_unequal() {
    for offset in [0, 8, 32, PublicKey::BYTES / 2, PublicKey::BYTES - 1] {
        let mut key = vec![0; PublicKey::BYTES];
        let zero = PublicKey::from_bytes(&key).unwrap();
        assert_eq!((zero == zero.clone(), zero != zero.clone()), (true, false));
        key[offset] = 1;
        let other = PublicKey::from_bytes(&key).unwrap();
        assert_eq!((other == zero, other != zero), (false, true));
        assert_ne!(other.key_id(), zero.key_id());
    }
}

#[test]
fn printing_a_secret_key_shows_only_the_start_of_its_public_key() {
    let start = &SECRET_V2.public_key().as_bytes()[..8];
    assert_eq!(
        format!("{:?}", *SECRET_V2),
        format!("SecretKey {{ public: PublicKey({start:02x?}..), .. }}")
    );
}

#[test]
fn cloned_keys_act_alike() {
    let secret = SECRET_V2.clone();
    assert_eq!(secret.prove(INPUT, &[0; 32]).unwrap().to_bytes(), *PROOF_V2);
    assert_eq!(secret.evaluate(INPUT), SECRET_V2.evaluate(INPUT));
    let public = SECRET_V2.public_key().clone();
    assert_eq!(public.as_bytes(), SECRET_V2.public_key().as_bytes());
    assert_eq!(
        verify(&public, INPUT, &PROOF_V2),
        Ok(SECRET_V2.evaluate(INPUT))
    );
}

#[test]
fn errors_have_distinct_messages() {
    use Error::*;
    let errors = [
        KeyLength,
        KeyRange,
        ProofLength,
        UnclearClaim,
        BodyEncoding,
        ChallengeMismatch,
        ProvingFailed,
    ];
    let messages: HashSet<_> = errors.iter().map(Error::to_string).collect();
    assert_eq!(messages.len(), errors.len());
}

#[test]
fn the_backend_is_named() {
    assert!(matches!(
        BACKEND,
        "integer" | "integer+neon" | "portable" | "wasm-simd128"
    ));
}

#[test]
fn a_proof_serves_only_its_own_input_key_and_protocol_version() {
    for input in [&b""[..], b"inpuT", b"input\0"] {
        assert_eq!(
            verify(SECRET_V2.public_key(), input, &PROOF_V2),
            Err(Error::ChallengeMismatch)
        );
        assert_eq!(
            verify(SECRET_V1.public_key(), input, &PROOF_V1),
            Err(Error::ChallengeMismatch)
        );
    }
    for offset in LAYER_OFFSETS {
        let mut key_v2 = SECRET_V2.public_key().as_bytes().to_vec();
        key_v2[offset] ^= 1;
        assert!(verify(&PublicKey::from_bytes(&key_v2).unwrap(), INPUT, &PROOF_V2).is_err());

        let mut key_v1 = SECRET_V1.public_key().as_bytes().to_vec();
        key_v1[offset] ^= 1;
        assert!(
            verify(
                &v1::public_key_from_bytes(&key_v1).unwrap(),
                INPUT,
                &PROOF_V1
            )
            .is_err()
        );
    }
    assert!(
        verify(
            SecretKey::from_seed(&[2; 32]).public_key(),
            INPUT,
            &PROOF_V2
        )
        .is_err()
    );
    assert!(
        verify(
            v1::secret_key_from_seed(&[2; 32]).public_key(),
            INPUT,
            &PROOF_V1
        )
        .is_err()
    );

    // Strict v1 <-> v2 domain separation
    assert!(verify(SECRET_V1.public_key(), INPUT, &PROOF_V2).is_err());
    assert!(verify(SECRET_V2.public_key(), INPUT, &PROOF_V1).is_err());
}

fn check_flips(bits: impl Iterator<Item = usize>, proof_ref: &[u8], accept: fn(&[u8]) -> bool) {
    for bit in bits {
        let mut proof = proof_ref.to_vec();
        proof[bit / 8] ^= 1 << (bit % 8);
        assert!(!accept(&proof), "bit {bit}");
    }
}

#[test]
fn every_flipped_bit_of_the_v2_body_is_refused() {
    check_flips(0..8 * BODY_BYTES, &PROOF_V2, is_accepted_v2);
}

#[test]
fn every_flipped_bit_of_the_v2_claim_is_refused() {
    check_flips(
        8 * BODY_BYTES..8 * PROOF_V2.len(),
        &PROOF_V2,
        is_accepted_v2,
    );
}

#[test]
fn every_flipped_bit_of_the_v1_body_and_claim_is_refused() {
    check_flips(0..8 * PROOF_V1.len(), &PROOF_V1, is_accepted_v1);
}

#[test]
fn every_other_length_is_refused_for_v2_and_v1() {
    assert_eq!(Proof::MAX_BYTES, 951);
    for (proof_ref, accept) in [
        (&*PROOF_V2, is_accepted_v2 as fn(&[u8]) -> bool),
        (&*PROOF_V1, is_accepted_v1),
    ] {
        for length in (0..Proof::MAX_BYTES + 10).filter(|&length| length != proof_ref.len()) {
            let mut proof = proof_ref.clone();
            proof.resize(length, 0x55);
            assert!(!accept(&proof), "length {length}");

            let allowed = (BODY_BYTES + 1..=Proof::MAX_BYTES).contains(&length);
            assert_eq!(
                Proof::from_bytes(&proof) != Err(Error::ProofLength),
                allowed
            );
        }
    }
}

#[test]
fn malformed_keys_are_refused() {
    for length in [0, PublicKey::BYTES - 1, PublicKey::BYTES + 1] {
        assert_eq!(
            PublicKey::from_bytes(&vec![0; length]),
            Err(Error::KeyLength)
        );
        assert_eq!(
            v1::public_key_from_bytes(&vec![0; length]),
            Err(Error::KeyLength)
        );
    }
    for &offset in LAYER_OFFSETS[2..].iter().chain(&[PublicKey::BYTES - 6]) {
        for (coefficient, error) in [(PRIME - 1, None), (PRIME, Some(Error::KeyRange))] {
            let mut key = SECRET_V2.public_key().as_bytes().to_vec();
            key[offset..][..6].copy_from_slice(&coefficient.to_le_bytes()[..6]);
            assert_eq!(PublicKey::from_bytes(&key).err(), error);
            assert_eq!(v1::public_key_from_bytes(&key).err(), error);
        }
    }
}

/// Tests run with overflow checks, so this also exercises the bounds on intermediate values.
#[test]
fn hostile_keys_and_bodies_are_refused_without_panicking() {
    let mut state = 1u64;
    let mut random_byte = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (state >> 56) as u8
    };

    for version in [ProtocolVersion::V2, ProtocolVersion::V1] {
        let mut fully_expanded = 0;
        for (filler, coefficient) in [(0, 0), (0xaa, PRIME / 2), (0xff, PRIME - 1)] {
            let mut key = vec![filler; PublicKey::BYTES];
            for bytes in key[LAYER_OFFSETS[2]..].chunks_mut(6) {
                bytes.copy_from_slice(&coefficient.to_le_bytes()[..6]);
            }
            let key = PublicKey::from_bytes_with_version(&key, version).unwrap();

            for length in [0, 1, 60, 400, 700, BODY_BYTES] {
                for random in [false, true] {
                    let mut proof = if version == ProtocolVersion::V2 {
                        PROOF_V2.clone()
                    } else {
                        PROOF_V1.clone()
                    };
                    proof[..length].fill_with(|| if random { random_byte() } else { 0xff });
                    proof[length..BODY_BYTES].fill(0);
                    let error = verify(&key, INPUT, &proof).unwrap_err();
                    fully_expanded += usize::from(error == Error::ChallengeMismatch);
                }
            }
        }
        assert!(fully_expanded >= 30);
    }
}
