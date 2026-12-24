//! Compact Post-Quantum Signed JWT / Bearer Token Example (`lattice-sig` Protocol v2).
//!
//! Demonstrates the cached-key niche where `lattice-sig-v2` shines using the built-in
//! zero-dependency [`lattice_sig::jwt`] engine:
//! - Verifiers cache each issuer's 323 kB `VerifyingKey` once in a `PqJwtKeyRing` indexed by its
//!   43-character canonical base64url `kid` (`base64url(key_id)` where
//!   `key_id = pk_hash[0..32]`).
//! - Every signed token carries only an ~886-byte pure-integer PQ signature (vs 2,420 bytes for
//!   ML-DSA-44 / FIPS 204 — a **2.73×** reduction in signature wire size!) AND verification
//!   yields a unique deterministic 32-byte VRF output that doubles as a verifiable token nullifier
//!   / `jti`.
//!
//! Usage: `cargo run --release --example pq_jwt`

use std::error::Error;
use std::time::Instant;

use lattice_sig::jwt::{
    PqJwtClaims, PqJwtKeyRing, ValidationOptions, b64url_decode, b64url_encode, issue_jwt,
    verify_jwt,
};
use lattice_sig::{BACKEND, SigningKey, VerifyingKey};

const B64URL: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() -> Result<(), Box<dyn Error>> {
    println!("=== Compact Post-Quantum JWT Demo (lattice-sig v2: SHAKE256 + 64B pk_hash) ===");
    println!("Backend: {BACKEND}\n");

    // 1. Issuer generates a Protocol v2 keypair (in production, seed comes from OS CSPRNG).
    let issuer_seed = [0x42u8; 32];
    let t_kg = Instant::now();
    let sk = SigningKey::from_seed(&issuer_seed);
    let kg_ms = t_kg.elapsed().as_secs_f64() * 1e3;

    // 2. Verifier receives the 323 kB public key once (e.g. JWKS / startup sync) and caches it
    //    inside a multi-issuer `PqJwtKeyRing` keyed by `kid = base64url(key_id)`.
    let pk_wire = sk.verifying_key().as_bytes().to_vec();
    let t_parse = Instant::now();
    let mut ring = PqJwtKeyRing::new();
    let kid = ring.insert_bytes(&pk_wire)?;
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1e3;

    println!(
        "Issuer keypair ready (keygen incl. shared matrices: {kg_ms:.2} ms, verifier parse: {parse_ms:.2} ms)"
    );
    println!(
        "  Cached VerifyingKey : {:>7} B ({:.1} KiB)",
        VerifyingKey::BYTES,
        VerifyingKey::BYTES as f64 / 1024.0
    );
    println!("  key_id (pk_hash[..32]): {}", hex(sk.key_id()));
    println!("  JWT header kid      : {kid}\n");

    // 3. Construct claims and sign/verify 10 randomized tokens to measure steady-state latency.
    let claims = PqJwtClaims::new()
        .with_sub("svc-inference-01")
        .with_iss("auth.internal")
        .with_aud("api-gateway")
        .with_iat(1_798_000_000)
        .with_exp(1_798_003_600)
        .with_extra("scope", "models:invoke tokens:verify");

    let opts = ValidationOptions::new()
        .at(1_798_000_120)
        .with_issuer("auth.internal")
        .with_audience("api-gateway")
        .require_exp();

    let mut sign_ms_total = 0.0;
    let mut verify_ms_total = 0.0;
    let mut last_token = String::new();
    let mut last_sig_bytes = Vec::new();
    let mut first_vrf_output = None;

    const RUNS: usize = 10;
    for i in 0..RUNS {
        let mut rng = [0u8; 32];
        rng[0] = i as u8;

        let t0 = Instant::now();
        let jwt = issue_jwt(&sk, &claims, &rng)?;
        sign_ms_total += t0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        let verified = verify_jwt(&ring, &jwt, &opts)?;
        verify_ms_total += t1.elapsed().as_secs_f64() * 1e3;

        let signing_input_end = jwt.rfind('.').unwrap();
        assert_eq!(
            verified.vrf_output,
            sk.evaluate(&jwt.as_bytes()[..signing_input_end])
        );
        if let Some(prev) = first_vrf_output {
            assert_eq!(
                prev, verified.vrf_output,
                "deterministic output must stay identical across randomized signatures"
            );
        } else {
            first_vrf_output = Some(verified.vrf_output);
        }

        last_sig_bytes = b64url_decode(&jwt[signing_input_end + 1..])?;
        last_token = jwt;
    }

    // 4. Negative checks: tampered payload, flipped sig bit, expired/wrong-aud, and strict
    //    RFC 4648 §3.5 canonical base64url trailing pad-bit rejection.
    let parts: Vec<&str> = last_token.split('.').collect();
    let tampered_payload = claims
        .to_json()?
        .replacen("models:invoke", "admin:superuser", 1);
    let tampered_jwt = format!(
        "{}.{}.{}",
        parts[0],
        b64url_encode(tampered_payload.as_bytes()),
        parts[2]
    );
    assert!(verify_jwt(&ring, &tampered_jwt, &opts).is_err());

    let mut flipped_sig = last_sig_bytes.clone();
    flipped_sig[42] ^= 0x01;
    let flipped_jwt = format!("{}.{}.{}", parts[0], parts[1], b64url_encode(&flipped_sig));
    assert!(verify_jwt(&ring, &flipped_jwt, &opts).is_err());

    assert!(verify_jwt(&ring, &last_token, &opts.clone().at(1_798_003_600)).is_err());
    assert!(verify_jwt(&ring, &last_token, &opts.clone().with_audience("other-api")).is_err());

    assert!(b64url_decode("A").is_err());
    assert!(b64url_decode("AAAAA").is_err());
    let base3 = ((last_sig_bytes.len() - 2) / 3) * 3;
    for sample in [
        &last_sig_bytes[..1],
        &last_sig_bytes[..2],
        &last_sig_bytes[..base3 + 1],
        &last_sig_bytes[..base3 + 2],
    ] {
        assert!(!sample.len().is_multiple_of(3));
        let canonical = b64url_encode(sample);
        assert_eq!(b64url_decode(&canonical)?, sample);
        let mut malleable = canonical.into_bytes();
        let last_idx = malleable.len() - 1;
        let orig_val = B64URL
            .iter()
            .position(|&c| c == malleable[last_idx])
            .unwrap();
        malleable[last_idx] = B64URL[orig_val ^ 1];
        assert!(
            b64url_decode(std::str::from_utf8(&malleable)?).is_err(),
            "non-canonical trailing base64url bits must be rejected"
        );
    }

    let signing_input_len = parts[0].len() + 1 + parts[1].len();
    let b64_len = |raw: usize| (raw * 4).div_ceil(3);
    let our_raw = last_sig_bytes.len();
    let our_b64 = b64_len(our_raw);
    let our_jwt = last_token.len();

    let mldsa44_raw = 2_420usize;
    let mldsa44_b64 = b64_len(mldsa44_raw);
    let mldsa44_jwt = signing_input_len + 1 + mldsa44_b64;

    let mldsa65_raw = 3_309usize;
    let mldsa65_b64 = b64_len(mldsa65_raw);
    let mldsa65_jwt = signing_input_len + 1 + mldsa65_b64;

    let slh128s_raw = 7_856usize;
    let slh128s_b64 = b64_len(slh128s_raw);
    let slh128s_jwt = signing_input_len + 1 + slh128s_b64;

    let breakeven_binary_pk = (VerifyingKey::BYTES - 1_312).div_ceil(mldsa44_b64 - our_b64);
    let breakeven_b64_pk =
        (b64_len(VerifyingKey::BYTES) - b64_len(1_312)).div_ceil(mldsa44_b64 - our_b64);

    println!(
        "Verified {RUNS}/{RUNS} randomized PQ JWTs + rejected tampered payload, flipped-bit sig, expired/wrong-aud & non-canonical base64url."
    );
    println!(
        "  Unique deterministic VRF token ID (jti): {}",
        hex(first_vrf_output.unwrap().as_bytes())
    );
    println!(
        "  Mean sign latency   ({RUNS} runs)         : {:.2} ms",
        sign_ms_total / RUNS as f64
    );
    println!(
        "  Mean verify latency ({RUNS} runs)         : {:.2} ms\n",
        verify_ms_total / RUNS as f64
    );

    println!("Wire-size comparison (header+payload = {signing_input_len} B):");
    println!(
        "{:<22} {:>10} {:>12} {:>12} {:>12}",
        "Algorithm", "Raw Sig", "Base64url", "Full JWT", "vs ML-DSA-44"
    );
    println!("{:-<72}", "");
    println!(
        "{:<22} {:>8} B {:>10} B {:>10} B {:>11.2}x smaller",
        "lattice-sig v2 (Cat 1)",
        our_raw,
        our_b64,
        our_jwt,
        mldsa44_jwt as f64 / our_jwt as f64
    );
    println!(
        "{:<22} {:>8} B {:>10} B {:>10} B {:>12}",
        "ML-DSA-44 (FIPS 204)", mldsa44_raw, mldsa44_b64, mldsa44_jwt, "1.00x (ref)"
    );
    println!(
        "{:<22} {:>8} B {:>10} B {:>10} B {:>11.2}x larger",
        "ML-DSA-65 (FIPS 204)",
        mldsa65_raw,
        mldsa65_b64,
        mldsa65_jwt,
        mldsa65_jwt as f64 / mldsa44_jwt as f64
    );
    println!(
        "{:<22} {:>8} B {:>10} B {:>10} B {:>11.2}x larger",
        "SLH-DSA-SHA2-128s",
        slh128s_raw,
        slh128s_b64,
        slh128s_jwt,
        slh128s_jwt as f64 / mldsa44_jwt as f64
    );
    println!(
        "\nCached-key amortization vs ML-DSA-44: {breakeven_binary_pk} tokens (binary key transfer) / {breakeven_b64_pk} tokens (base64url JWKS); ~1.42 MB parsed RAM/key."
    );
    println!(
        "Sample JWT prefix: {}... (total {} chars)",
        &last_token[..72],
        last_token.len()
    );

    Ok(())
}
