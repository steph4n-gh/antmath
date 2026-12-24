//! Valgrind / ctgrind release-binary constant-time taint verifier for `lattice-sig`.
//!
//! Build (release Linux x86-64 with full LTO / `-O3`):
//!   cargo +1.99.0 build --release --target x86_64-unknown-linux-gnu --example ct_valgrind --features ct-valgrind
//!
//! Run inside Docker (`antmath-ct-valgrind:amd64`):
//!   valgrind --tool=memcheck --track-origins=yes --error-exitcode=42 ./ct_valgrind <test>
//!
//! Available `<test>` targets:
//!   positive-control   Intentional secret branch (MUST fail with Valgrind exit code 42)
//!   vrf-primitives     SHAKE128/SHAKE256 + volatile erase/erase_bytes on tainted buffers
//!   ct                 ct::Choice + ct::RangeChecks (zero declassify)
//!   fixed-weight       sample::fixed_weight on tainted stream (zero declassify)
//!   gauss              gauss::sample_slice (C_TAILS + Z_TAILS + edge coins, zero declassify)
//!   ring               field + NTT + Matrix::product + sum_of_products + batch8 (zero declassify)
//!   evaluate-v2        SecretKey::evaluate v2 (tainted k, then tainted k + msg, zero declassify)
//!   evaluate-v1        SecretKey::evaluate v1 (tainted k, then tainted k + msg, zero declassify)
//!   prove-inner        Full inner prover steps 1-5 on tainted secrets (zero declassify)
//!   from-seed-v2       End-to-end SecretKey::from_seed (v2, SPEC.md §7 boundaries only)
//!   from-seed-v1       End-to-end SecretKey::from_seed_v1 (v1, SPEC.md §7 boundaries only)
//!   prove-v2           End-to-end SecretKey::prove (v2, SPEC.md §7 boundaries only)
//!   prove-v1           End-to-end SecretKey::prove (v1, SPEC.md §7 boundaries only)
//!   all                Run all constant-time tests (excluding positive-control)

use lattice_sig::ProtocolVersion;
use lattice_sig::valgrind_ct::{audit, running_on_valgrind};

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "all".to_string());

    if running_on_valgrind() == 0 {
        eprintln!(
            "ERROR: ct_valgrind must run under Valgrind on Linux x86-64 (RUNNING_ON_VALGRIND == 0)."
        );
        std::process::exit(2);
    }

    match mode.as_str() {
        "positive-control" | "positive-control-branch" => {
            let v = audit::positive_control_secret_branch();
            println!("positive-control-branch completed (val={v:#x})");
        }
        "positive-control-index" => {
            let v = audit::positive_control_secret_index();
            println!("positive-control-index completed (val={v:#x})");
        }
        "positive-control-raw-ternary" => {
            let v = audit::positive_control_raw_ternary();
            println!("positive-control-raw-ternary completed (val={v})");
        }
        "vrf-primitives" => {
            audit::check_vrf_primitives();
            println!("PASS: vrf-primitives");
        }
        "ct" => {
            audit::check_ct_primitives();
            println!("PASS: ct");
        }
        "fixed-weight" => {
            audit::check_sample_fixed_weight();
            println!("PASS: fixed-weight");
        }
        "gauss" => {
            audit::check_gauss_sample_slice();
            println!("PASS: gauss");
        }
        "ring" => {
            audit::check_ring_field_ntt_matrix();
            println!("PASS: ring");
        }
        "evaluate-v2" => {
            audit::check_evaluate(ProtocolVersion::V2);
            println!("PASS: evaluate-v2");
        }
        "evaluate-v1" => {
            audit::check_evaluate(ProtocolVersion::V1);
            println!("PASS: evaluate-v1");
        }
        "prove-inner" => {
            audit::check_prove_inner_primitives();
            println!("PASS: prove-inner");
        }
        "from-seed-v2" => {
            audit::check_from_seed(ProtocolVersion::V2);
            println!("PASS: from-seed-v2");
        }
        "from-seed-v1" => {
            audit::check_from_seed(ProtocolVersion::V1);
            println!("PASS: from-seed-v1");
        }
        "prove-v2" => {
            audit::check_prove(ProtocolVersion::V2);
            println!("PASS: prove-v2");
        }
        "prove-v1" => {
            audit::check_prove(ProtocolVersion::V1);
            println!("PASS: prove-v1");
        }
        "all" => {
            audit::check_vrf_primitives();
            println!("PASS: vrf-primitives");
            audit::check_ct_primitives();
            println!("PASS: ct");
            audit::check_sample_fixed_weight();
            println!("PASS: fixed-weight");
            audit::check_gauss_sample_slice();
            println!("PASS: gauss");
            audit::check_ring_field_ntt_matrix();
            println!("PASS: ring");
            audit::check_evaluate(ProtocolVersion::V2);
            println!("PASS: evaluate-v2");
            audit::check_evaluate(ProtocolVersion::V1);
            println!("PASS: evaluate-v1");
            audit::check_prove_inner_primitives();
            println!("PASS: prove-inner");
            audit::check_from_seed(ProtocolVersion::V2);
            println!("PASS: from-seed-v2");
            audit::check_from_seed(ProtocolVersion::V1);
            println!("PASS: from-seed-v1");
            audit::check_prove(ProtocolVersion::V2);
            println!("PASS: prove-v2");
            audit::check_prove(ProtocolVersion::V1);
            println!("PASS: prove-v1");
            println!("ALL 12 VALGRIND CT-TAINT SUITES PASSED (0 ERRORS)");
        }
        other => {
            eprintln!("Unknown test mode: {other}");
            std::process::exit(3);
        }
    }
}
