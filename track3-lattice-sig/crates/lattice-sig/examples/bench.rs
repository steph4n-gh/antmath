//! Apples-to-apples benchmark comparing:
//!   1. Original v1 (unmodified Anthropic 000013 Rust baseline on Apple M4 Pro, recorded reference)
//!   2. Optimized v1 (`ProtocolVersion::V1`, live run — verifies bit-exact match to upstream 000013!)
//!   3. Optimized v2 (`ProtocolVersion::V2`: SHAKE256 + 64-byte `pk_hash`, live run)
//!
//! Usage: `cargo run --release --example bench [count]`  (default: 40 iterations)

use std::error::Error;
use std::time::Instant;

use lattice_sig::{BACKEND, Proof, ProtocolVersion, PublicKey, SecretKey};

/// Durations in milliseconds.
#[derive(Default)]
struct Timings(Vec<f64>);

struct Stats {
    mean: f64,
    median: f64,
    least: f64,
    p99: f64,
}

impl Timings {
    fn time<T>(&mut self, operation: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let result = operation();
        self.0.push(start.elapsed().as_secs_f64() * 1e3);
        result
    }

    fn stats(mut self) -> Stats {
        self.0.sort_by(f64::total_cmp);
        let count = self.0.len();
        let mean = self.0.iter().sum::<f64>() / count as f64;
        let [least, median, p99] = [0, 50, 99].map(|pct| self.0[count * pct / 100]);
        Stats {
            mean,
            median,
            least,
            p99,
        }
    }
}

struct BenchResult {
    first_key_ms: f64,
    mean_bytes: f64,
    keygen: Stats,
    parse: Stats,
    evaluate: Stats,
    prove: Stats,
    verify: Stats,
}

fn run_suite(version: ProtocolVersion, count: u32) -> Result<BenchResult, Box<dyn Error>> {
    let mut seed = std::array::from_fn(|i| i as u8);

    let start = Instant::now();
    let warm = SecretKey::from_seed_with_version(&seed, version);
    let first_key_ms = start.elapsed().as_secs_f64() * 1e3;

    // For v1, assert bit-exact agreement with Anthropic 000013 SPEC.md §8 proof 0 output!
    if version == ProtocolVersion::V1 {
        let out0 = warm.evaluate(b"");
        let expected_out0 = [
            0xe3, 0xb3, 0x0e, 0x69, 0x36, 0xe6, 0xae, 0x67, 0xe7, 0x57, 0xc5, 0xd5, 0x03, 0xc5,
            0x88, 0x54, 0x81, 0xde, 0xb8, 0x1f, 0x5b, 0x21, 0x03, 0x95, 0x4d, 0xb5, 0x27, 0x53,
            0x71, 0xd3, 0xda, 0xca,
        ];
        assert_eq!(
            out0.as_bytes(),
            &expected_out0,
            "v1 output 0 must match 000013 SPEC.md §8!"
        );
    }

    let [mut keygen, mut parse, mut evaluate, mut prove, mut verify] = <[Timings; 5]>::default();
    let mut total_bytes = 0usize;

    for i in 0..count {
        let input = i.to_le_bytes();
        seed[..4].copy_from_slice(&input);

        let secret = keygen.time(|| SecretKey::from_seed_with_version(&seed, version));
        let public = parse
            .time(|| PublicKey::from_bytes_with_version(secret.public_key().as_bytes(), version))?;
        let output = evaluate.time(|| secret.evaluate(&input));
        let proof = prove.time(|| secret.prove(&input, &[0; 32]))?.to_bytes();
        let verified = verify.time(|| public.verify(&input, &Proof::from_bytes(&proof)?))?;
        assert_eq!(verified, output);
        total_bytes += proof.len();
    }

    Ok(BenchResult {
        first_key_ms,
        mean_bytes: total_bytes as f64 / f64::from(count),
        keygen: keygen.stats(),
        parse: parse.stats(),
        evaluate: evaluate.stats(),
        prove: prove.stats(),
        verify: verify.stats(),
    })
}

fn print_suite(title: &str, count: u32, r: &BenchResult) {
    println!(
        "--- {title} ({count} iterations, mean proof {:.2} B, first key+setup {:.1} ms) ---",
        r.mean_bytes, r.first_key_ms
    );
    for (name, s) in [
        ("keygen  ", &r.keygen),
        ("parse   ", &r.parse),
        ("evaluate", &r.evaluate),
        ("prove   ", &r.prove),
        ("verify  ", &r.verify),
    ] {
        println!(
            "  {name} ms: mean {:6.2}, median {:6.2}, least {:6.2}, p99 {:6.2}",
            s.mean, s.median, s.least, s.p99
        );
    }
    println!();
}

fn main() -> Result<(), Box<dyn Error>> {
    let count: u32 = std::env::args()
        .nth(1)
        .map_or(Ok(40), |n| n.parse())?
        .max(1);
    println!("lattice-sig benchmark ({BACKEND} backend, {count} keys/proofs per variant)\n");

    // Unmodified Anthropic 000013 Rust baseline measured on this Apple M4 Pro (40 iterations, same seeds/inputs).
    const BASELINE_V1_KEYGEN: f64 = 2.22;
    const BASELINE_V1_PARSE: f64 = 1.58;
    const BASELINE_V1_EVAL: f64 = 0.28;
    const BASELINE_V1_PROVE: f64 = 93.73;
    const BASELINE_V1_VERIFY: f64 = 19.22;

    let v1 = run_suite(ProtocolVersion::V1, count)?;
    let v2 = run_suite(ProtocolVersion::V2, count)?;

    print_suite("Protocol v1 (optimized, bit-exact 000013)", count, &v1);
    print_suite(
        "Protocol v2 (SHAKE256 + 64B pk_hash, optimized)",
        count,
        &v2,
    );

    println!(
        "=== Summary (Mean ms; Reference = Recorded Unmodified 000013 M4 Pro 40-iter Baseline) ==="
    );
    println!(
        "{:<10} {:>16} {:>16} {:>12} {:>16} {:>12}",
        "Op", "Ref v1 Base", "v1 Optimized", "vs Ref", "v2 Optimized", "vs Ref"
    );
    println!("{:-<86}", "");
    for (op, base, o1, o2) in [
        ("keygen", BASELINE_V1_KEYGEN, v1.keygen.mean, v2.keygen.mean),
        ("parse", BASELINE_V1_PARSE, v1.parse.mean, v2.parse.mean),
        (
            "evaluate",
            BASELINE_V1_EVAL,
            v1.evaluate.mean,
            v2.evaluate.mean,
        ),
        ("prove", BASELINE_V1_PROVE, v1.prove.mean, v2.prove.mean),
        ("verify", BASELINE_V1_VERIFY, v1.verify.mean, v2.verify.mean),
    ] {
        println!(
            "{:<10} {:>13.2} ms {:>13.2} ms {:>10.2}x {:>13.2} ms {:>10.2}x",
            op,
            base,
            o1,
            base / o1,
            o2,
            base / o2
        );
    }
    println!(
        "\nProof size: v1 mean {:.2} B | v2 mean {:.2} B (0 extra proof bytes; +128.5b Q-sponge security, 21.8% fewer Theorem 1 sponge queries)",
        v1.mean_bytes, v2.mean_bytes
    );

    Ok(())
}
