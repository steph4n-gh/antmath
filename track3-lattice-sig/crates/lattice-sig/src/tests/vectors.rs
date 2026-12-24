//! Every category 1 field of vectors.json and more_vectors.json (SPEC.md §8).

use std::sync::LazyLock;

use super::hex;
use super::json::Json;
use super::sha256::sha256;
use crate::ct::RangeChecks;
use crate::expand::{Response, challenge, fan, first_message};
use crate::function::HashedInput;
use crate::hash::{self, ProtocolVersion};
use crate::keys::{Secrets, shared_entries};
use crate::prove::State;
use crate::tables::{C_TABLE, C_TAILS, Z_TABLE, Z_TAILS};
use crate::verify::decode;
use crate::{Error, Output, Proof, PublicKey, SecretKey, SigningKey, VerifyingKey};

static VECTORS: LazyLock<Json> =
    LazyLock::new(|| Json::parse(include_str!("../../vectors/vectors.json")));
static MORE_VECTORS: LazyLock<Json> =
    LazyLock::new(|| Json::parse(include_str!("../../vectors/more_vectors.json")));

fn seed(vectors: &Json) -> [u8; 32] {
    vectors["seed"].bytes().try_into().unwrap()
}

/// SHA-256 of the numbers' decimal forms, joined by commas.
fn digest<T: ToString>(numbers: &[T]) -> String {
    let decimals: Vec<_> = numbers.iter().map(T::to_string).collect();
    sha256(decimals.join(",").as_bytes())
}

fn texts(list: &Json) -> Vec<&str> {
    list.list().iter().map(Json::text).collect()
}

#[test]
fn tables() {
    let tables = &VECTORS["1"]["tables"];
    assert_eq!(digest(&C_TAILS), tables["Gc"].text());
    assert_eq!(digest(&Z_TAILS), tables["Gz"].text());
    assert_eq!(digest(&C_TABLE), tables["Fc"].text());
    assert_eq!(digest(&Z_TABLE), tables["Fz"].text());
}

#[test]
fn shared_matrices() {
    let ours =
        (0..6).map(|layer| digest(shared_entries(ProtocolVersion::V1, layer).as_flattened()));
    assert_eq!(texts(&VECTORS["1"]["matrices"]), ours.collect::<Vec<_>>());
}

#[test]
fn key_generation() {
    let vectors = &VECTORS["1"];
    let secrets = Secrets::new(ProtocolVersion::V1, &seed(vectors));
    assert_eq!(
        texts(&vectors["secrets"]),
        secrets
            .s
            .iter()
            .map(|s| digest(s.as_flattened()))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        texts(&vectors["noises"]),
        secrets
            .e
            .iter()
            .map(|e| digest(e.as_flattened()))
            .collect::<Vec<_>>()
    );

    let secret = SecretKey::from_seed_v1(&seed(vectors));
    assert_eq!(PublicKey::BYTES, vectors["pk_bytes"].number());
    assert_eq!(
        sha256(secret.public_key().as_bytes()),
        vectors["pk_sha256"].text()
    );
}

#[test]
fn intermediate_values_of_the_first_proof() {
    let vectors = &VECTORS["1"];
    let expected = &vectors["first_proof"];
    let secret = SecretKey::from_seed_v1(&seed(vectors));
    let key = secret.public_key();

    let input = HashedInput::new(key, b"");
    let w = input
        .dot(&secret.k)
        .map(|w| format!("{:#x}{:032x}", w.high, w.low));
    assert_eq!(texts(&expected["w"]), w);

    let coin_seed = [&secret.seed[..], &[0; 34]].concat();
    let state = State::draw(&mut input.hash.stream(hash::COINS, &coin_seed));
    assert_eq!(
        digest(
            [
                &[state.response.c][..],
                &state.response.z,
                &state.masks.0[0],
                &state.masks.0[1]
            ]
            .concat()
            .as_flattened()
        ),
        expected["first_state"].text()
    );

    let proof = Proof::from_bytes(&vectors["proofs"].list()[0]["proof"].bytes()).unwrap();
    let (Response { c, z }, stretched, exhausted) = decode(key, &proof.body);
    assert!(exhausted);
    assert_eq!(digest(&c), expected["c"].text());
    assert_eq!(digest(z.as_flattened()), expected["z"].text());
    assert_eq!(
        digest(stretched.as_flattened()),
        expected["z_after_layer_2"].text()
    );

    let responses = fan(key, &c, stretched.clone(), &mut RangeChecks::new());
    assert_eq!(
        digest(responses.concat().as_flattened()),
        expected["responses"].text()
    );

    let message = first_message(key, &input, &proof.claim, &c, stretched);
    assert_eq!(sha256(&message.bytes), expected["message_sha256"].text());
    assert_eq!(
        hex(&challenge(&input, &message).0),
        expected["challenge"].text()
    );
}

/// Checks each proof, its output, and the step at which each earlier attempt was dropped.
fn check_proofs(vectors: &Json, count: usize) {
    let secret = SecretKey::from_seed_v1(&seed(vectors));
    let public = PublicKey::from_bytes_v1(secret.public_key().as_bytes()).unwrap();
    assert_eq!(vectors["proofs"].list().len(), count);

    for case in vectors["proofs"].list() {
        let input = case["x"].bytes();
        let randomness = case["rnd"].bytes().try_into().unwrap();
        let mut dropped = Vec::new();
        let proof = secret
            .prove_observed(&input, &randomness, &mut dropped)
            .unwrap();
        let dropped: Vec<_> = dropped
            .iter()
            .map(|step| format!("{step:?}").to_lowercase())
            .collect();
        assert_eq!(dropped, texts(&case["refused"]));
        assert_eq!(hex(&proof.to_bytes()), case["proof"].text());

        let output = secret.evaluate(&input);
        assert_eq!(hex(output.as_bytes()), case["output"].text());
        assert_eq!(public.verify(&input, &proof), Ok(output));
    }
}

#[test]
fn proofs() {
    check_proofs(&VECTORS["1"], 12);
}

#[test]
fn proofs_that_exercise_the_guards() {
    check_proofs(&MORE_VECTORS["1"], 9);
}

fn verify_edge(vectors: &Json, case: &Json) -> Result<Output, Error> {
    let owner = if case.get("seed").is_some() {
        case
    } else {
        vectors
    };
    let mut key = SecretKey::from_seed_v1(&seed(owner))
        .public_key()
        .as_bytes()
        .to_vec();
    if let Some(patch) = case.get("pk_patch").map(Json::bytes) {
        key[case["pk_offset"].number()..][..patch.len()].copy_from_slice(&patch);
        assert_eq!(sha256(&key), case["pk_sha256"].text());
    }
    let proof = Proof::from_bytes(&case["proof"].bytes())?;
    PublicKey::from_bytes_v1(&key)?.verify(&case["x"].bytes(), &proof)
}

/// Each refused edge case is wrong in only one way, so the error is checked too.
fn check_edges(vectors: &Json, errors: &[(&str, Option<Error>)]) {
    assert_eq!(vectors["edges"].list().len(), errors.len());
    for (case, &(name, error)) in vectors["edges"].list().iter().zip(errors) {
        assert!(case["case"].text().starts_with(name));
        let result = verify_edge(vectors, case);
        assert_eq!(result.err(), error, "{name}");
        match result {
            Ok(output) => assert_eq!(hex(output.as_bytes()), case["output"].text()),
            Err(_) => assert_eq!(case["output"], Json::Null),
        }
    }
}

#[test]
fn edge_cases() {
    check_edges(
        &VECTORS["1"],
        &[
            ("longest claim", None),
            ("claim shifted by a third", None),
            ("claim not clear", Some(Error::UnclearClaim)),
            ("coder does not end at zero", Some(Error::BodyEncoding)),
            ("one more byte", Some(Error::ChallengeMismatch)),
            ("no claim", Some(Error::ProofLength)),
        ],
    );
    check_edges(
        &MORE_VECTORS["1"],
        &[
            ("claim one byte too long", Some(Error::ProofLength)),
            (
                "only the last parity is wrong",
                Some(Error::ChallengeMismatch),
            ),
            ("q added to a coefficient", Some(Error::KeyRange)),
        ],
    );
}

#[test]
fn v2_deterministic_vectors_and_domain_separation() {
    let seed: [u8; 32] = std::array::from_fn(|i| i as u8);
    let sk_v2 = SecretKey::from_seed(&seed);
    let pk_v2 = PublicKey::from_bytes(sk_v2.public_key().as_bytes()).unwrap();
    let sk_v1 = SecretKey::from_seed_v1(&seed);

    assert_eq!(sk_v2.version(), ProtocolVersion::V2);
    assert_eq!(pk_v2.version(), ProtocolVersion::V2);
    assert_eq!(sk_v1.version(), ProtocolVersion::V1);
    assert_eq!(sk_v2.key_id(), pk_v2.key_id());
    assert_eq!(*pk_v2.pk_hash(), hash::compute_pk_hash(pk_v2.as_bytes()));
    assert_eq!(pk_v2.key_id().as_slice(), &pk_v2.pk_hash()[..32]);
    assert_ne!(sk_v2.public_key().as_bytes(), sk_v1.public_key().as_bytes());

    // Pinned Protocol v2 key digests for seed 00 01 .. 1f.
    assert_eq!(
        sha256(pk_v2.as_bytes()),
        "7630b95ca91274a305f6b31f357f117ed7a2a6c142d9302dc8dd46041880ecb8"
    );
    assert_eq!(
        hex(pk_v2.pk_hash()),
        "c8ba0bb84713c460ddb7e31f21a3163a6c85d05ad2f76dda09eb67f65b1d29505ec1f17f4683a63559abd2991b579f5699cb139f1e3661c52d175b8e85a7b817"
    );
    assert_eq!(
        hex(pk_v2.key_id()),
        "c8ba0bb84713c460ddb7e31f21a3163a6c85d05ad2f76dda09eb67f65b1d2950"
    );

    let signer = SigningKey::from_seed(&seed);
    let verifier = VerifyingKey::from_bytes(signer.verifying_key().as_bytes()).unwrap();
    assert_eq!(signer.key_id(), sk_v2.key_id());
    assert_eq!(verifier.key_id(), sk_v2.key_id());
    assert_eq!(signer.pk_hash(), sk_v2.pk_hash());
    assert_eq!(verifier.pk_hash(), sk_v2.pk_hash());

    type V2Case<'a> = (&'a [u8], [u8; 32], usize, &'a str, &'a str);
    let cases: [V2Case<'_>; 3] = [
        (
            b"",
            [0u8; 32],
            885,
            "0f5754f9579e33f378330a662a11210603f39cba219d8726cf3ce3ef377af093",
            "0c966ecf4c74b960f8a1b9751e3852bc9a13a3ca2ca142b2fac0ea6077aeeda6",
        ),
        (
            b"lattice-sig-v2-vector-1",
            [1u8; 32],
            885,
            "6f52ec230cfc3586e92fbd1c5f153bbcb8729fbca4a71ba7cf6e0b32f8e3f211",
            "6b2c4dfe57820eba387205bd0624e5b3fc00e93017a82e176331fa276f0e6639",
        ),
        (
            b"compact post-quantum cached-key token",
            [0x42u8; 32],
            886,
            "21030f2b00bb100618cd12a57c1bdbb228de208b82982004c9b1ccd6329bff62",
            "94468963878ed74643dd40c9481479e1c2106fd06b2edb30ea32ebfee5987d54",
        ),
    ];

    for (msg, rnd, expected_len, expected_proof_sha, expected_out) in cases {
        let proof = sk_v2.prove(msg, &rnd).unwrap();
        let proof_bytes = proof.to_bytes();
        let out = sk_v2.evaluate(msg);
        assert_eq!(proof_bytes.len(), expected_len);
        assert_eq!(sha256(&proof_bytes), expected_proof_sha);
        assert_eq!(hex(out.as_bytes()), expected_out);
        assert_eq!(pk_v2.verify(msg, &proof), Ok(out));

        let sig = signer.sign(msg, &rnd).unwrap();
        assert_eq!(sig.to_bytes(), proof_bytes);
        assert_eq!(sig.len(), expected_len);
        assert_eq!(verifier.verify(msg, &sig), Ok(out));

        // Domain separation: v2 proof must fail under v1 key (both same seed and same raw pk bytes).
        assert!(sk_v1.public_key().verify(msg, &proof).is_err());
        let pk_v2_as_v1 = PublicKey::from_bytes_v1(pk_v2.as_bytes()).unwrap();
        assert!(pk_v2_as_v1.verify(msg, &proof).is_err());

        // And v1 proof must fail under v2 key (both same seed and same raw pk bytes).
        let proof_v1 = sk_v1.prove(msg, &rnd).unwrap();
        assert!(pk_v2.verify(msg, &proof_v1).is_err());
        let pk_v1_as_v2 = PublicKey::from_bytes(sk_v1.public_key().as_bytes()).unwrap();
        assert!(pk_v1_as_v2.verify(msg, &proof_v1).is_err());
        assert_ne!(sk_v1.evaluate(msg), out);
    }
}
