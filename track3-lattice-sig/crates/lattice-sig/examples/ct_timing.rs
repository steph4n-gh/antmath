//! `dudect`-style Welch's t-test constant-time timing verification for `lattice-sig`.
//!
//! Runs interleaved, randomly ordered trials per experiment on `SecretKey::evaluate` (Protocol v2)
//! (default: 24,000; minimum: 2,000 for quick runs; >= 20,000 recommended for full `dudect` runs)
//! with identical cache footprints between Class 0 and Class 1, plus multiple upper-percentile
//! crops (matching Reparaz, Balasch, Verbauwhede 2017 `dudect` methodology) to filter OS
//! preemption spikes.
//!
//! Includes a mandatory timing positive control (intentional secret-dependent extra work) to
//! verify the harness detects real timing differences (`|t| >> 4.5`).
//!
//! Usage:
//!   cargo run --release --example ct_timing [trials_per_experiment]
//!   (default: 24,000; minimum: 2,000 for quick runs; >= 20,000 recommended for full dudect runs)

use std::hint::black_box;
use std::time::Instant;

use lattice_sig::{BACKEND, SecretKey};

struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for chunk in buf.chunks_mut(8) {
            let w = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&w[..chunk.len()]);
        }
    }
}

struct WelchResult {
    n0: usize,
    n1: usize,
    mean0_ns: f64,
    mean1_ns: f64,
    sd0_ns: f64,
    sd1_ns: f64,
    t_stat: f64,
}

fn welch_t(class0: &[u64], class1: &[u64]) -> WelchResult {
    if class0.len() < 2 || class1.len() < 2 {
        return WelchResult {
            n0: class0.len(),
            n1: class1.len(),
            mean0_ns: f64::NAN,
            mean1_ns: f64::NAN,
            sd0_ns: f64::NAN,
            sd1_ns: f64::NAN,
            t_stat: f64::NAN,
        };
    }
    let n0 = class0.len() as f64;
    let n1 = class1.len() as f64;
    let mean0 = class0.iter().map(|&x| x as f64).sum::<f64>() / n0;
    let mean1 = class1.iter().map(|&x| x as f64).sum::<f64>() / n1;
    let var0 = class0
        .iter()
        .map(|&x| {
            let d = x as f64 - mean0;
            d * d
        })
        .sum::<f64>()
        / (n0 - 1.0);
    let var1 = class1
        .iter()
        .map(|&x| {
            let d = x as f64 - mean1;
            d * d
        })
        .sum::<f64>()
        / (n1 - 1.0);
    let diff = mean0 - mean1;
    let se = (var0 / n0 + var1 / n1).sqrt();
    let t_stat = if se == 0.0 {
        if diff == 0.0 {
            0.0
        } else {
            diff.signum() * f64::INFINITY
        }
    } else {
        diff / se
    };
    WelchResult {
        n0: class0.len(),
        n1: class1.len(),
        mean0_ns: mean0,
        mean1_ns: mean1,
        sd0_ns: var0.sqrt(),
        sd1_ns: var1.sqrt(),
        t_stat,
    }
}

fn run_experiment(
    name: &str,
    trials: usize,
    rng: &mut XorShift64,
    mut measure: impl FnMut(u8, usize) -> u64,
) -> f64 {
    // Generate randomized interleaved class sequence (50/50 split).
    let mut classes = Vec::with_capacity(trials);
    for i in 0..trials {
        classes.push((i & 1) as u8);
    }
    // Fisher-Yates shuffle.
    for i in (1..trials).rev() {
        let j = (rng.next_u64() as usize) % (i + 1);
        classes.swap(i, j);
    }

    // Warmup both classes (not recorded).
    for w in 0..200 {
        let _ = black_box(measure((w & 1) as u8, w));
    }

    let mut samples: Vec<(u8, u64)> = Vec::with_capacity(trials);
    for (idx, &cls) in classes.iter().enumerate() {
        let dt = measure(cls, idx);
        samples.push((cls, dt));
    }

    // Compute pooled upper-percentile cutoffs across all samples (standard dudect cropping).
    let mut all_ns: Vec<u64> = samples.iter().map(|&(_, t)| t).collect();
    all_ns.sort_unstable();

    let crops: &[(&str, f64)] = &[
        ("raw (100%)", 1.00),
        ("p99 crop  ", 0.99),
        ("p95 crop  ", 0.95),
        ("p90 crop  ", 0.90),
        ("p75 crop  ", 0.75),
        ("p50 crop  ", 0.50),
    ];

    println!("--- {name} ({trials} interleaved trials) ---");
    println!(
        "  {:<12} {:>7} {:>7} {:>10} {:>10} {:>9} {:>9} {:>9} {:>9}",
        "Crop", "n0", "n1", "mean0(us)", "mean1(us)", "delta(us)", "sd0(us)", "sd1(us)", "Welch t"
    );

    let mut max_abs_t_cropped = 0.0f64;
    for &(label, pct) in crops {
        let cutoff_idx = ((all_ns.len() as f64 * pct).ceil() as usize)
            .saturating_sub(1)
            .min(all_ns.len() - 1);
        let cutoff = all_ns[cutoff_idx];
        let c0: Vec<u64> = samples
            .iter()
            .filter(|&&(cls, t)| cls == 0 && t <= cutoff)
            .map(|&(_, t)| t)
            .collect();
        let c1: Vec<u64> = samples
            .iter()
            .filter(|&&(cls, t)| cls == 1 && t <= cutoff)
            .map(|&(_, t)| t)
            .collect();
        let w = welch_t(&c0, &c1);
        if pct <= 0.95 {
            let abs_t = w.t_stat.abs();
            if max_abs_t_cropped.is_nan() || abs_t.is_nan() || abs_t > max_abs_t_cropped {
                max_abs_t_cropped = abs_t;
            }
        }
        println!(
            "  {:<12} {:>7} {:>7} {:>10.3} {:>10.3} {:>+9.3} {:>9.3} {:>9.3} {:>+9.3}",
            label,
            w.n0,
            w.n1,
            w.mean0_ns / 1e3,
            w.mean1_ns / 1e3,
            (w.mean0_ns - w.mean1_ns) / 1e3,
            w.sd0_ns / 1e3,
            w.sd1_ns / 1e3,
            w.t_stat
        );
    }
    println!(
        "  max |t| across p95/p90/p75/p50 crops: {:.3} (dudect threshold: 4.500)\n",
        max_abs_t_cropped
    );
    max_abs_t_cropped
}

#[inline(never)]
fn non_ct_positive_control(secret_bit: u8, input: &[u8; 32]) -> u64 {
    let mut acc = 0u64;
    let rounds = if secret_bit == 0 { 200 } else { 240 };
    for r in 0..rounds {
        for &b in input {
            acc = acc
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(b as u64 ^ r);
        }
    }
    black_box(acc)
}

fn main() {
    let trials: usize = std::env::args()
        .nth(1)
        .map_or(24_000, |s| s.parse().expect("valid integer trials"))
        .max(2_000);

    println!(
        "=== dudect Welch's t-test Constant-Time Benchmark (lattice-sig v2, backend={BACKEND}) ==="
    );
    println!(
        "Trials per experiment: {trials} (interleaved random order, matched cache footprint)\n"
    );

    let mut rng = XorShift64(0x9e37_79b9_7f4a_7c15);

    // 0. Mandatory timing positive control (must produce |t| >> 4.5).
    let ctrl_msg = [0x5au8; 32];
    let pos_t = run_experiment(
        "POSITIVE CONTROL (intentional 200 vs 240 loop iterations)",
        4_000,
        &mut rng,
        |cls, _| {
            let t0 = Instant::now();
            let v = non_ct_positive_control(black_box(cls), black_box(&ctrl_msg));
            let dt = t0.elapsed().as_nanos() as u64;
            black_box(v);
            dt
        },
    );
    assert!(
        pos_t > 10.0,
        "positive control failed to trigger clear timing separation (|t|={pos_t:.3})"
    );

    // Build matched 16-slot pools so Class 0 and Class 1 have identical L1/L2 cache footprint.
    const POOL: usize = 16;
    let fixed_seed = [0x42u8; 32];
    let fixed_sk = SecretKey::from_seed(&fixed_seed);
    let fixed_key_pool: Vec<SecretKey> = (0..POOL).map(|_| fixed_sk.clone()).collect();
    let random_key_pool: Vec<SecretKey> = (0..POOL)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill_bytes(&mut s);
            SecretKey::from_seed(&s)
        })
        .collect();
    let zero_seed_sk = SecretKey::from_seed(&[0x00u8; 32]);
    let zero_key_pool: Vec<SecretKey> = (0..POOL).map(|_| zero_seed_sk.clone()).collect();

    let fixed_msg = [0x00u8; 32];
    let fixed_msg_pool: [[u8; 32]; POOL] = [fixed_msg; POOL];
    let mut random_msg_pool = [[0u8; 32]; POOL];
    for m in &mut random_msg_pool {
        rng.fill_bytes(m);
    }

    // 1. Fixed key vs. Random keys (same message).
    let t_key = run_experiment(
        "Experiment 1: SecretKey::evaluate (fixed key vs random keys, 32 B msg)",
        trials,
        &mut rng,
        |cls, idx| {
            let slot = idx % POOL;
            let sk = if cls == 0 {
                &fixed_key_pool[slot]
            } else {
                &random_key_pool[slot]
            };
            let t0 = Instant::now();
            let out = sk.evaluate(black_box(&fixed_msg));
            let dt = t0.elapsed().as_nanos() as u64;
            black_box(out);
            dt
        },
    );

    // 2. Fixed message vs. Random messages (same key).
    let t_msg = run_experiment(
        "Experiment 2: SecretKey::evaluate (fixed 0x00*32 msg vs random 32 B msgs)",
        trials,
        &mut rng,
        |cls, idx| {
            let slot = idx % POOL;
            let msg = if cls == 0 {
                &fixed_msg_pool[slot]
            } else {
                &random_msg_pool[slot]
            };
            let t0 = Instant::now();
            let out = fixed_sk.evaluate(black_box(msg));
            let dt = t0.elapsed().as_nanos() as u64;
            black_box(out);
            dt
        },
    );

    // 3. Edge-case all-zero seed key vs. Random keys (different fixed 0xFF*32 message).
    let edge_msg = [0xffu8; 32];
    let t_edge = run_experiment(
        "Experiment 3: SecretKey::evaluate (all-zero seed key vs random keys, 0xFF*32 msg)",
        trials,
        &mut rng,
        |cls, idx| {
            let slot = idx % POOL;
            let sk = if cls == 0 {
                &zero_key_pool[slot]
            } else {
                &random_key_pool[slot]
            };
            let t0 = Instant::now();
            let out = sk.evaluate(black_box(&edge_msg));
            let dt = t0.elapsed().as_nanos() as u64;
            black_box(out);
            dt
        },
    );

    println!("=== SUMMARY ===");
    println!("  Positive control max |t| (p95..p50)     : {pos_t:.3} (expected >> 4.5 -> PASS)");
    println!("  Exp 1 (fixed vs random key) max |t|     : {t_key:.3} (threshold 4.5)");
    println!("  Exp 2 (fixed vs random msg) max |t|     : {t_msg:.3} (threshold 4.5)");
    println!("  Exp 3 (all-zero vs random key) max |t|  : {t_edge:.3} (threshold 4.5)");
}
