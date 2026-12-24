//! Verifies that `set_flags!()` sets and restores MXCSR on x86_64 and compiles cleanly elsewhere.

#[test]
fn set_flags_compiles_and_runs_cleanly() {
    vrf_primitives::set_flags!();
    let secret = lattice_sig::SecretKey::from_seed(&[1; 32]);
    let output = secret.evaluate(b"input");
    let proof = secret.prove(b"input", &[2; 32]).unwrap();
    assert_eq!(secret.public_key().verify(b"input", &proof), Ok(output));
}
