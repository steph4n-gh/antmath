//! Valgrind / ctgrind binary taint-tracking helpers and internal primitive harnesses.
//!
//! Only compiled when `--features ct-valgrind` is explicitly enabled. Uses Valgrind's standard
//! x86-64 Linux client request ABI (`VG_USERREQ__MAKE_MEM_UNDEFINED` = `0x4d43_0001`,
//! `VG_USERREQ__MAKE_MEM_DEFINED` = `0x4d43_0002`, `VG_USERREQ__RUNNING_ON_VALGRIND` = `0x1001`).

#![allow(unsafe_code)]

use std::mem::size_of_val;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const VG_USERREQ_RUNNING_ON_VALGRIND: usize = 0x1001;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const VG_USERREQ_MAKE_MEM_UNDEFINED: usize = 0x4d43_0001;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const VG_USERREQ_MAKE_MEM_DEFINED: usize = 0x4d43_0002;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const VG_USERREQ_GET_VBITS: usize = 0x4d43_0008;

/// Executes a raw Valgrind client request on Linux x86-64.
///
/// Exact preamble from `/usr/include/valgrind/valgrind.h` (`PLAT_amd64_linux`):
/// `rolq $3, %rdi; rolq $13, %rdi; rolq $61, %rdi; rolq $51, %rdi; xchgq %rbx, %rbx`
/// with `rax = &args[0]` and `rdx = default_return` (output in `rdx`).
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline(never)]
fn client_request(default_ret: usize, req: usize, arg1: usize, arg2: usize, arg3: usize) -> usize {
    let args: [usize; 6] = [req, arg1, arg2, arg3, 0, 0];
    let result: usize;
    unsafe {
        std::arch::asm!(
            "rol rdi, 3",
            "rol rdi, 13",
            "rol rdi, 61",
            "rol rdi, 51",
            "xchg rbx, rbx",
            in("rax") args.as_ptr(),
            inout("rdx") default_ret => result,
            // Memory clobber (default when `nomem` is absent) forces reload after taint/declassify.
            options(nostack),
        );
    }
    result
}

/// Returns non-zero when executing under Valgrind on Linux x86-64.
pub fn running_on_valgrind() -> usize {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        client_request(0, VG_USERREQ_RUNNING_ON_VALGRIND, 0, 0, 0)
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        0
    }
}

/// Marks `[ptr .. ptr + len)` as UNDEFINED (secret/tainted) in Valgrind memcheck.
#[inline(never)]
pub fn taint_mem(ptr: *const u8, len: usize) {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let _ = client_request(0, VG_USERREQ_MAKE_MEM_UNDEFINED, ptr as usize, len, 0);
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (ptr, len);
    }
}

/// Marks `[ptr .. ptr + len)` as DEFINED (public/declassified) in Valgrind memcheck.
#[inline(never)]
pub fn declassify_mem(ptr: *const u8, len: usize) {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let _ = client_request(0, VG_USERREQ_MAKE_MEM_DEFINED, ptr as usize, len, 0);
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (ptr, len);
    }
}

/// Silently inspects Valgrind's shadow V-bits for `[ptr .. ptr + len)` without emitting any
/// Memcheck error, returning `true` iff at least one bit is UNDEFINED (tainted).
#[inline(never)]
pub fn has_tainted_bytes(ptr: *const u8, len: usize) -> bool {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if len == 0 || running_on_valgrind() == 0 {
            return false;
        }
        let mut vbits = vec![0u8; len];
        let rc = client_request(
            0,
            VG_USERREQ_GET_VBITS,
            ptr as usize,
            vbits.as_mut_ptr() as usize,
            len,
        );
        assert_eq!(rc, 1, "VALGRIND_GET_VBITS failed (rc={rc})");
        vbits.iter().any(|&b| b != 0)
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (ptr, len);
        false
    }
}

/// Marks a slice of secret values as UNDEFINED in Valgrind memcheck and silently asserts via
/// `VALGRIND_GET_VBITS` that Valgrind recorded the undefined shadow V-bits.
#[inline(never)]
pub fn taint_slice<T>(slice: &mut [T]) {
    let ptr = slice.as_ptr() as *const u8;
    let len = size_of_val(slice);
    taint_mem(ptr, len);
    if len > 0 && running_on_valgrind() != 0 {
        assert!(
            has_tainted_bytes(ptr, len),
            "VALGRIND_GET_VBITS reported 0 tainted bits immediately after taint_slice!"
        );
    }
}

/// Marks a slice of public output values as DEFINED in Valgrind memcheck.
#[inline(never)]
pub fn declassify_slice<T>(slice: &mut [T]) {
    declassify_mem(slice.as_ptr() as *const u8, size_of_val(slice));
}

/// Marks a single scalar value UNDEFINED and reloads it via volatile read so register copies
/// carry Valgrind's undefined shadow bits.
#[inline(never)]
pub fn taint_val<T: Copy>(mut val: T) -> T {
    taint_mem(&mut val as *mut T as *const u8, std::mem::size_of::<T>());
    unsafe { std::ptr::read_volatile(&val) }
}

/// Marks a single scalar value DEFINED and reloads it via volatile read.
#[inline(never)]
pub fn declassify_val<T: Copy>(mut val: T) -> T {
    declassify_mem(&mut val as *mut T as *const u8, std::mem::size_of::<T>());
    unsafe { std::ptr::read_volatile(&val) }
}

/// Marks a single `bool` DEFINED at an explicit `SPEC.md §7` declassification point.
#[inline(never)]
pub fn declassify_bool(b: bool) -> bool {
    let mut byte = b as u8;
    declassify_mem(&mut byte as *mut u8, 1);
    unsafe { std::ptr::read_volatile(&byte) != 0 }
}

/// Hidden audit harness exposing internal primitives for release-binary Valgrind runs.
pub mod audit {
    use super::{declassify_slice, declassify_val, has_tainted_bytes, taint_slice, taint_val};
    use crate::claim::Claim;
    use crate::ct::{Choice, RangeChecks};
    use crate::expand::{ExpandScratch, challenge_direct, guard_check, stretch};
    use crate::function::HashedInput;
    use crate::hash::{self, ProtocolVersion, xof_versioned};
    use crate::keys::{SecretKey, Secrets};
    use crate::params::{FIRST_SECRET_WEIGHT, PRIME, RANKS, TESTS};
    use crate::prove::gauss::{SplitTails, sample_slice};
    use crate::prove::{Movement, State};
    use crate::ring::field::{Constant, Fq, SplitWord, redc_27};
    use crate::ring::{self, BATCH, BatchInput, DEGREE, Matrix, Poly, Rows4Batch8, ntt};
    use crate::sample;
    use crate::tables::{C_TAILS, Z_TAILS};

    use std::sync::atomic::{AtomicU64, Ordering};

    static SINK: AtomicU64 = AtomicU64::new(0);

    #[inline(never)]
    fn branch_hit() -> u64 {
        let v = SINK.load(Ordering::Relaxed).wrapping_add(0x1111_2222);
        SINK.store(v, Ordering::Relaxed);
        std::hint::black_box(v)
    }

    #[inline(never)]
    fn branch_miss() -> u64 {
        let v = SINK.load(Ordering::Relaxed).wrapping_add(0x3333_4444);
        SINK.store(v, Ordering::Relaxed);
        std::hint::black_box(v)
    }

    /// Mandatory positive control #1: genuine conditional jump on a tainted secret byte.
    /// Valgrind MUST report `Conditional jump or move depends on uninitialised value(s)` (exit 42).
    #[inline(never)]
    pub fn positive_control_secret_branch() -> u64 {
        let mut secret = [0x55u8; 16];
        taint_slice(&mut secret);
        let b = unsafe { std::ptr::read_volatile(&secret[0]) };
        let res = if b == 0x55 {
            branch_hit()
        } else {
            branch_miss()
        };
        declassify_val(res)
    }

    /// Mandatory positive control #2: secret-dependent memory address (table lookup on tainted byte).
    /// Valgrind MUST report `Use of uninitialised value of size 8` on the address computation (exit 42).
    #[inline(never)]
    pub fn positive_control_secret_index() -> u8 {
        let mut table = [0u8; 256];
        for (i, slot) in table.iter_mut().enumerate() {
            *slot = (i as u8).wrapping_mul(37).wrapping_add(13);
        }
        let mut secret = [0x55u8; 16];
        taint_slice(&mut secret);
        let idx = unsafe { std::ptr::read_volatile(&secret[0]) } as usize;
        // Force a real memory read indexed by tainted `idx` and branch on it / pass to address.
        let val = unsafe { std::ptr::read_volatile(table.as_ptr().add(idx)) };
        let res = if val == table[0x55] {
            branch_hit()
        } else {
            branch_miss()
        };
        let _ = declassify_val(res);
        declassify_val(val)
    }

    /// Checks that `sample::ternary`'s rejection loop DOES branch on `byte == 255` when
    /// `SPEC.md §7` declassification is NOT applied — proving Valgrind sees secret taint through
    /// SHAKE256 into `sample::ternary`!
    #[inline(never)]
    pub fn positive_control_raw_ternary() -> i32 {
        let mut seed = [0x51u8; 32];
        taint_slice(&mut seed);
        let mut stream = xof_versioned(ProtocolVersion::V2, hash::SECRETS, &seed);
        let mut out = [0i32; 256];
        let mut filled = 0usize;
        while filled < 256 {
            let mut b = [0u8; 1];
            stream.fill(&mut b);
            // Mirrors `sample::ternary` WITHOUT Choice::declassify.
            if b[0] < 255 {
                let byte = b[0] as i32;
                let third = (byte * 171) >> 9;
                out[filled] = byte - 3 * third - 1;
                filled += 1;
            }
        }
        declassify_slice(&mut out);
        out[0]
    }

    /// Tests `ct::Choice` and `ct::RangeChecks` on tainted inputs with ZERO internal declassification.
    #[inline(never)]
    pub fn check_ct_primitives() {
        let test_vals: [i64; 8] = [-1_000_000, -1, 0, 1, 42, -42, i64::MIN / 2, i64::MAX / 2];
        for &raw in &test_vals {
            let x = taint_val(raw);
            let a = taint_val(raw.wrapping_mul(3) ^ 0x55aa);
            let b = taint_val(raw.wrapping_add(77));
            let c_neg = Choice::negative(x);
            let c_odd = Choice::odd(x as u64);
            let combined = (c_neg & !c_odd) | (!c_neg & c_odd);
            let sel64 = combined.select(a, b);
            let sel128 = combined.select_u128(a as u128, b as u128);
            let expected_cond = (raw < 0) ^ ((raw & 1) != 0);
            assert_eq!(
                declassify_val(sel64),
                if expected_cond {
                    raw.wrapping_mul(3) ^ 0x55aa
                } else {
                    raw.wrapping_add(77)
                }
            );
            assert_eq!(
                declassify_val(sel128),
                if expected_cond {
                    (raw.wrapping_mul(3) ^ 0x55aa) as u128
                } else {
                    raw.wrapping_add(77) as u128
                }
            );
        }

        for val in -5..15 {
            let mut rc = RangeChecks::new();
            let tv = taint_val(val);
            rc.within(tv, 0, 10);
            rc.keeps_from_ends(tv, 2, 10);
            let passed = rc.passed();
            let expected = (2..8).contains(&val);
            let got = declassify_val(passed.select(1, 0)) != 0;
            assert_eq!(got, expected);
        }
    }

    /// Tests `sample::fixed_weight` on a tainted secret stream (ZERO declassification).
    #[inline(never)]
    pub fn check_sample_fixed_weight() {
        let mut seed = [0x29u8; 32];
        let expected = {
            let mut s = xof_versioned(ProtocolVersion::V2, hash::SECRETS, &seed);
            sample::fixed_weight(&mut s, RANKS[0], FIRST_SECRET_WEIGHT)
        };
        taint_slice(&mut seed);
        let mut stream = xof_versioned(ProtocolVersion::V2, hash::SECRETS, &seed);
        let mut got = sample::fixed_weight(&mut stream, RANKS[0], FIRST_SECRET_WEIGHT);
        assert!(
            has_tainted_bytes(got[0].as_ptr() as *const u8, std::mem::size_of_val(&got[0])),
            "taint did not propagate through sample::fixed_weight!"
        );
        for poly in &mut got {
            declassify_slice(poly);
        }
        assert_eq!(got, expected);
    }

    /// Tests `gauss::sample_slice` on BOTH `C_TAILS` and `Z_TAILS` (aligned + unaligned lengths +
    /// edge-case coins spanning all 4 limb tiers) with ZERO declassification.
    #[inline(never)]
    pub fn check_gauss_sample_slice() {
        let c_split = SplitTails::new(&C_TAILS);
        let z_split = SplitTails::new(&Z_TAILS);

        // 131 coins (exercises 16*8 = 128 batched draws + 3 remainder draws).
        let mut coins = vec![0u8; 131 * 16];
        xof_versioned(ProtocolVersion::V2, 7, b"valgrind-gauss").fill(&mut coins);
        // Inject edge-case coins hitting z3, z2, z1, 0, u128::MAX boundaries.
        let edge_us: [u128; 12] = [
            0,
            1,
            u128::MAX,
            u128::MAX - 1,
            Z_TAILS[0] << 1,
            (Z_TAILS[0] << 1) - 1,
            Z_TAILS[z_split.z3] << 1,
            (Z_TAILS[z_split.z3] << 1) - 1,
            Z_TAILS[z_split.z2] << 1,
            (Z_TAILS[z_split.z2] << 1) - 1,
            Z_TAILS[z_split.z1] << 1,
            (Z_TAILS[z_split.z1] << 1) - 1,
        ];
        for (i, &u) in edge_us.iter().enumerate() {
            coins[16 * i..16 * i + 16].copy_from_slice(&u.to_le_bytes());
        }

        let mut expected_z = vec![0i32; 131];
        sample_slice(&z_split, &coins, &mut expected_z);
        let mut expected_c = vec![0i32; 35];
        sample_slice(&c_split, &coins[..35 * 16], &mut expected_c);

        taint_slice(&mut coins);

        let mut got_z = vec![0i32; 131];
        sample_slice(&z_split, &coins, &mut got_z);
        assert!(
            has_tainted_bytes(
                got_z.as_ptr() as *const u8,
                std::mem::size_of_val(got_z.as_slice())
            ),
            "taint did not propagate through gauss::sample_slice (Z_TAILS)!"
        );
        declassify_slice(&mut got_z);
        assert_eq!(got_z, expected_z);

        let mut got_c = vec![0i32; 35];
        sample_slice(&c_split, &coins[..35 * 16], &mut got_c);
        assert!(
            has_tainted_bytes(
                got_c.as_ptr() as *const u8,
                std::mem::size_of_val(got_c.as_slice())
            ),
            "taint did not propagate through gauss::sample_slice (C_TAILS)!"
        );
        declassify_slice(&mut got_c);
        assert_eq!(got_c, expected_c);
    }

    /// Tests `ring::field`, `ring::ntt`, `Matrix::product`, `Matrix::sum_of_products`, and
    /// `rows4_sum_of_products_batch8_inplace` on tainted secret vectors (ZERO declassification).
    #[inline(never)]
    pub fn check_ring_field_ntt_matrix() {
        // 1. Field helpers on tainted inputs.
        let w = Constant::new(111_395_257_068_977);
        for &raw in &[
            -PRIME + 1,
            -1,
            0,
            1,
            PRIME / 2,
            PRIME / 2 + 1,
            PRIME - 1,
            3 * PRIME - 5,
        ] {
            let x = taint_val(raw);
            let r = ring::raise(x);
            let c = ring::centre(Fq::new(x).canonical());
            let m = (Fq::new(x) * w).canonical();
            let sw = SplitWord::from_canonical(m);
            let red = redc_27(sw.lo as u64, sw.hi as u64, sw.hi as u64);
            assert_eq!(declassify_val(r), ring::raise(raw));
            assert_eq!(declassify_val(c), ring::centre(Fq::new(raw).canonical()));
            assert_eq!(declassify_val(m), (Fq::new(raw) * w).canonical());
            assert_eq!(
                declassify_val(red),
                redc_27(
                    SplitWord::from_canonical((Fq::new(raw) * w).canonical()).lo as u64,
                    SplitWord::from_canonical((Fq::new(raw) * w).canonical()).hi as u64,
                    SplitWord::from_canonical((Fq::new(raw) * w).canonical()).hi as u64,
                )
            );
        }

        // 2. NTT forward + inverse + Matrix::product + Matrix::sum_of_products + batch8.
        let sk = SecretKey::from_seed(&[0x13u8; 32]);
        let pk = sk.public_key();
        let mut poly_c: Poly = std::array::from_fn(|n| ((n as i32 * 5) % 9) - 4);
        let mut vec_z: Vec<Poly> = (0..RANKS[0])
            .map(|i| std::array::from_fn(|n| (((i * 31 + n * 7) % 11) as i32) - 5))
            .collect();

        // Untainted references.
        let mut a_ref = [Fq::ZERO; DEGREE];
        for n in 0..DEGREE {
            a_ref[n] = Fq::new(poly_c[n] as i64);
        }
        ntt::forward(&mut a_ref);
        let mut res_ref = a_ref.map(|x| x.canonical());
        ntt::inverse_inplace_canonical(&mut res_ref);

        let a_mat = Matrix::new(
            &crate::keys::shared_entries(ProtocolVersion::V2, 0),
            RANKS[0],
        );
        let expected_prod = a_mat.product(&vec_z);
        let expected_phase = pk.phase(0, poly_c, &vec_z);

        // Taint secret polynomials!
        taint_slice(&mut poly_c);
        for p in &mut vec_z {
            taint_slice(p);
        }

        let mut a_t = [Fq::ZERO; DEGREE];
        for n in 0..DEGREE {
            a_t[n] = Fq::new(poly_c[n] as i64);
        }
        ntt::forward(&mut a_t);
        let mut res_t = a_t.map(|x| x.canonical());
        ntt::inverse_inplace_canonical(&mut res_t);
        declassify_slice(&mut res_t);
        assert_eq!(res_t, res_ref);

        let mut got_prod = a_mat.product(&vec_z);
        assert!(
            has_tainted_bytes(
                got_prod[0].as_ptr() as *const u8,
                std::mem::size_of_val(&got_prod[0])
            ),
            "taint did not propagate through Matrix::product!"
        );
        for row in &mut got_prod {
            declassify_slice(row);
        }
        assert_eq!(got_prod, expected_prod);

        let mut got_phase = pk.phase(0, poly_c, &vec_z);
        for row in &mut got_phase {
            declassify_slice(row);
        }
        assert_eq!(got_phase, expected_phase);

        // Batch8 matrix path (Layer 3 / Fan).
        let mut z_fan: Vec<Poly> = (0..RANKS[3])
            .map(|i| std::array::from_fn(|n| ((i * 17 + n) % 100) as i32))
            .collect();
        let expected_b8 = {
            let mut input = BatchInput::with_cols(RANKS[3]);
            let c_b = [poly_c.map(|_| 1); BATCH];
            let z_refs: [&[Poly]; BATCH] = std::array::from_fn(|_| z_fan.as_slice());
            input.load_polys(&c_b, &z_refs);
            let mut out: Rows4Batch8 = [[[0; DEGREE]; BATCH]; 4];
            pk.phase_rows4_batch8_inplace(2, 0, &input, &mut out);
            out
        };
        let mut c_b_t = [[1i32; DEGREE]; BATCH];
        for p in &mut c_b_t {
            taint_slice(p);
        }
        for p in &mut z_fan {
            taint_slice(p);
        }
        let mut input_t = BatchInput::with_cols(RANKS[3]);
        let z_refs_t: [&[Poly]; BATCH] = std::array::from_fn(|_| z_fan.as_slice());
        input_t.load_polys(&c_b_t, &z_refs_t);
        let mut out_t: Rows4Batch8 = [[[0; DEGREE]; BATCH]; 4];
        pk.phase_rows4_batch8_inplace(2, 0, &input_t, &mut out_t);
        for r in 0..4 {
            for l in 0..BATCH {
                declassify_slice(&mut out_t[r][l]);
            }
        }
        assert_eq!(out_t, expected_b8);
    }

    /// Tests `SecretKey::evaluate` (both v2 and v1):
    /// 1. Tainted `sk.k`, public `input`.
    /// 2. Tainted `sk.k` AND tainted `input`.
    ///
    /// ZERO internal declassification hooks are executed!
    #[inline(never)]
    pub fn check_evaluate(version: ProtocolVersion) {
        let mut sk = SecretKey::from_seed_with_version(&[0x33u8; 32], version);
        let mut msg = *b"constant-time-evaluate-payload-32";
        let expected = sk.evaluate(&msg);

        // Case A: taint only sk.k (36 * 256 i32s).
        for p in &mut sk.k {
            taint_slice(p);
        }
        let out_a = sk.evaluate(&msg);
        let mut out_a_bytes = *out_a.as_bytes();
        assert!(
            has_tainted_bytes(out_a_bytes.as_ptr(), out_a_bytes.len()),
            "taint did not propagate from sk.k to evaluate() Output!"
        );
        declassify_slice(&mut out_a_bytes);
        assert_eq!(&out_a_bytes, expected.as_bytes());

        // Case B: taint BOTH sk.k AND input message.
        taint_slice(&mut msg);
        let out_b = sk.evaluate(&msg);
        let mut out_b_bytes = *out_b.as_bytes();
        assert!(
            has_tainted_bytes(out_b_bytes.as_ptr(), out_b_bytes.len()),
            "taint did not propagate from (sk.k, msg) to evaluate() Output!"
        );
        declassify_slice(&mut out_b_bytes);
        assert_eq!(&out_b_bytes, expected.as_bytes());
    }

    /// Tests prover inner-loop CT steps (`State::draw_from_bytes`, `Movement::from_secrets`,
    /// `stretch(Masks)`, `challenge_direct`, `walk`, `is_bounded`, `guard_check`) with ALL secrets
    /// tainted and ZERO internal declassification!
    #[inline(never)]
    pub fn check_prove_inner_primitives() {
        let seed = [0x44u8; 32];
        let sk = SecretKey::from_seed(&seed);
        let pk = sk.public_key();
        let input = HashedInput::new(pk, b"inner-prove-ct");
        let claim = Claim::shortest(&input.dot(&sk.k)).unwrap();

        // Build a tainted Movement from tainted Secrets (bypassing ternary rejection).
        let mut secrets = Secrets::new(ProtocolVersion::V2, &seed);
        for layer in &mut secrets.s {
            for poly in layer {
                taint_slice(poly);
            }
        }
        for layer in &mut secrets.e {
            for poly in layer {
                taint_slice(poly);
            }
        }
        let movement = Movement::from_secrets(&secrets);

        // Pre-squeeze coins and taint them.
        let mut coin_buf = vec![0u8; (38_272 + TESTS) * 16];
        input
            .hash
            .stream(hash::COINS, &[0x99u8; 66])
            .fill(&mut coin_buf);
        taint_slice(&mut coin_buf);

        // 1. Draw (Gaussian CDF scans across 38,272 draws).
        let mut state = State::draw_from_bytes(&coin_buf[..38_272 * 16]);

        // 2. Commit (Stretch with Masks + Fan + Layer 7 + Dot + Challenge).
        let mut scratch = ExpandScratch::new();
        let stretched = stretch(pk, &state.response, &mut state.masks);
        let challenge = challenge_direct(
            pk,
            &input,
            &claim,
            &state.response.c,
            stretched,
            &mut scratch,
        );

        // 3. Walk (all 128 steps on tainted state, movement, challenge, coins).
        let survived = crate::prove::walk_for_audit(
            &mut state,
            &movement,
            &challenge,
            &coin_buf[38_272 * 16..],
        );
        assert!(
            has_tainted_bytes(
                state.response.c.as_ptr() as *const u8,
                std::mem::size_of_val(&state.response.c)
            ),
            "taint did not propagate through draw + walk!"
        );
        assert!(
            has_tainted_bytes(challenge.0.as_ptr(), challenge.0.len()),
            "taint did not propagate through stretch + challenge_direct!"
        );
        let survived_mask = survived.select(1, 0);
        assert!(
            has_tainted_bytes(&survived_mask as *const i64 as *const u8, 8),
            "taint did not propagate to walk survived Choice!"
        );
        let _survived_pub = declassify_val(survived_mask);

        // 4. Bound check.
        let bounded = crate::prove::is_bounded_for_audit(&state.response);
        let bounded_mask = bounded.select(1, 0);
        assert!(
            has_tainted_bytes(&bounded_mask as *const i64 as *const u8, 8),
            "taint did not propagate to is_bounded Choice!"
        );
        let _bounded_pub = declassify_val(bounded_mask);

        // 5. Guard check (Stretch + Fan + Layer 7 + Dot + RangeChecks).
        let stretched2 = stretch(pk, &state.response, &mut state.masks);
        let guarded = guard_check(
            pk,
            &input,
            &claim,
            &state.response.c,
            stretched2,
            &mut scratch,
        );
        let guarded_mask = guarded.select(1, 0);
        assert!(
            has_tainted_bytes(&guarded_mask as *const i64 as *const u8, 8),
            "taint did not propagate to guard_check Choice!"
        );
        let _guarded_pub = declassify_val(guarded_mask);

        // Verify Challenge::bit does not branch on tainted challenge bytes.
        let mut acc = 0i64;
        for j in 0..TESTS {
            acc ^= challenge.bit(j).select(j as i64, -1);
        }
        let _ = declassify_val(acc);
    }

    /// End-to-end `SecretKey::from_seed` with tainted 32-byte `seed`.
    /// Uses ONLY the SPEC.md §7 declassification points (ternary draw rejection bit + public key
    /// prefix `t_1..t_6` before deriving `A_7`).
    #[inline(never)]
    pub fn check_from_seed(version: ProtocolVersion) {
        let mut seed = [0x51u8; 32];
        let expected_pk = SecretKey::from_seed_with_version(&seed, version)
            .public_key()
            .as_bytes()
            .to_vec();
        taint_slice(&mut seed);
        let mut sk = SecretKey::from_seed_with_version(&seed, version);
        // Secret fields sk.k and sk.movement MUST remain tainted after from_seed!
        assert!(
            has_tainted_bytes(
                sk.k[0].as_ptr() as *const u8,
                std::mem::size_of_val(&sk.k[0])
            ),
            "taint did not propagate from seed to sk.k in from_seed!"
        );
        assert!(
            has_tainted_bytes(
                sk.movement.z_ext[0].as_ptr() as *const u8,
                std::mem::size_of_val(&sk.movement.z_ext[0]),
            ),
            "taint did not propagate from seed to sk.movement in from_seed!"
        );
        let mut got_pk = sk.public_key().as_bytes().to_vec();
        declassify_slice(&mut got_pk);
        assert_eq!(got_pk, expected_pk);
        // Also ensure Drop erasure of tainted SecretKey has 0 CT errors!
        sk.erase();
    }

    /// End-to-end `SecretKey::prove` with tainted `sk.seed`, `sk.k`, `sk.movement`, and `rng`.
    /// Uses ONLY the SPEC.md §7 declassification points (public claim, step 3-5 verdicts, and
    /// post-guard public state in step 6).
    #[inline(never)]
    pub fn check_prove(version: ProtocolVersion) {
        let seed = [0x61u8; 32];
        let mut rng = [0x72u8; 32];
        let msg = b"end-to-end-prove-valgrind";
        let expected = SecretKey::from_seed_with_version(&seed, version)
            .prove(msg, &rng)
            .unwrap()
            .to_bytes();

        let mut sk = SecretKey::from_seed_with_version(&seed, version);
        // Taint ALL secret fields inside SecretKey and RNG!
        taint_slice(&mut sk.seed);
        for p in &mut sk.k {
            taint_slice(p);
        }
        taint_slice(&mut sk.movement.c_ext);
        for p in &mut sk.movement.z_ext {
            taint_slice(p);
        }
        for p in &mut sk.movement.m0_ext {
            taint_slice(p);
        }
        for p in &mut sk.movement.m1_ext {
            taint_slice(p);
        }
        sk.movement.norm = taint_val(sk.movement.norm);
        sk.movement.decay_norm = taint_val(sk.movement.decay_norm);
        taint_slice(&mut rng);

        let proof = sk.prove(msg, &rng).unwrap();
        let mut got = proof.to_bytes();
        declassify_slice(&mut got);
        assert_eq!(got, expected);
    }

    /// Tests `vrf-primitives` Keccak (SHAKE128/SHAKE256) and volatile `erase`/`erase_bytes`
    /// on tainted buffers.
    #[inline(never)]
    pub fn check_vrf_primitives() {
        let mut secret = [0xabu8; 257];
        let expected128 = vrf_primitives::keccak::Xof::shake128()
            .with(&secret)
            .finish()
            .read::<64>();
        let expected256 = vrf_primitives::keccak::Shake256::hash::<64>(&secret);

        taint_slice(&mut secret);
        let mut got128 = vrf_primitives::keccak::Xof::shake128()
            .with(&secret)
            .finish()
            .read::<64>();
        let mut got256 = vrf_primitives::keccak::Shake256::hash::<64>(&secret);
        assert!(has_tainted_bytes(got128.as_ptr(), got128.len()));
        assert!(has_tainted_bytes(got256.as_ptr(), got256.len()));
        declassify_slice(&mut got128);
        declassify_slice(&mut got256);
        assert_eq!(got128, expected128);
        assert_eq!(got256, expected256);

        // Volatile erasure of tainted bytes must make them defined & zero without any CT error.
        vrf_primitives::secret::erase_bytes(&mut secret);
        assert!(!has_tainted_bytes(secret.as_ptr(), secret.len()));
        assert!(secret.iter().all(|&b| b == 0));

        let mut words = [0x1234_5678_9abc_def0u64; 32];
        taint_slice(&mut words);
        vrf_primitives::secret::erase(&mut words);
        assert!(!has_tainted_bytes(
            words.as_ptr() as *const u8,
            std::mem::size_of_val(&words)
        ));
        assert!(words.iter().all(|&w| w == 0));
    }
}

#[cfg(test)]
mod tests {
    use super::audit;

    #[test]
    fn positive_control_sink_is_thread_safe_under_miri() {
        let t1 = std::thread::spawn(audit::positive_control_secret_branch);
        let t2 = std::thread::spawn(audit::positive_control_secret_branch);
        let _ = t1.join().unwrap();
        let _ = t2.join().unwrap();
    }
}
