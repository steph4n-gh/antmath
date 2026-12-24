//! Cross-platform `Drop` & temporary-secret zeroization integration tests.
//!
//! Uses a serialized, zero-initializing `#[global_allocator]` spy inspecting heap allocations
//! strictly *before* `System.dealloc` (every allocated byte is initialized via `alloc_zeroed`,
//! preventing uninitialized-memory UB even on `Vec` spare capacity) to prove:
//! 1. Dropping a `SecretKey` (without calling `erase` manually) volatile-zeroizes its heap secret
//!    vectors (`k`, `z_ext`, `m0_ext`, `m1_ext`) before deallocation.
//! 2. `SecretKey::from_seed` volatile-zeroizes all temporary secret buffers (`Secrets`, `ternary`,
//!    `Movement` scratch, AND all 7 NTT-transformed `v_hat` secret vectors for `s₀..s₆`) before
//!    freeing them.
//! 3. `SecretKey::prove` volatile-zeroizes the 614,400-byte `coin_buf`, Gaussian draw arrays,
//!    `BatchInput` NTT buffers, and `State` masks before freeing them.

use lattice_sig::SecretKey;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

struct SpyAlloc;

static RECORDING: AtomicBool = AtomicBool::new(false);
static EVENTS: Mutex<Vec<(usize, usize)>> = Mutex::new(Vec::new()); // (size, nonzero_bytes)
static TEST_LOCK: Mutex<()> = Mutex::new(());

#[global_allocator]
static GLOBAL: SpyAlloc = SpyAlloc;

unsafe impl GlobalAlloc for SpyAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // Zero-initialize every allocation so spare `Vec` capacity is initialized and reading
        // `0..layout.size()` in `dealloc` is sound under Miri / strict Rust provenance rules.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let Ok(new_layout) = Layout::from_size_align(new_size, layout.align()) else {
            return std::ptr::null_mut();
        };
        let new_ptr = unsafe { System.alloc_zeroed(new_layout) };
        if !new_ptr.is_null() {
            unsafe {
                std::ptr::copy_nonoverlapping(ptr, new_ptr, layout.size().min(new_size));
                System.dealloc(ptr, layout);
            }
        }
        new_ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if RECORDING.load(Ordering::SeqCst) && layout.size() >= 1024 {
            // Temporarily pause recording while pushing into EVENTS so our own Vec reallocs are ignored.
            RECORDING.store(false, Ordering::SeqCst);
            // SAFETY: `ptr` owns `layout.size()` initialized bytes (zero-allocated in `alloc`/`realloc`)
            // immediately prior to `System.dealloc`.
            let slice = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            let nonzero = slice.iter().filter(|&&b| b != 0).count();
            if let Ok(mut guard) = EVENTS.lock() {
                guard.push((layout.size(), nonzero));
            }
            RECORDING.store(true, Ordering::SeqCst);
        }
        unsafe { System.dealloc(ptr, layout) }
    }
}

fn capture_deallocs<F: FnOnce()>(f: F) -> Vec<(usize, usize)> {
    let _serial = TEST_LOCK.lock().unwrap();
    EVENTS.lock().unwrap().clear();
    RECORDING.store(true, Ordering::SeqCst);
    f();
    RECORDING.store(false, Ordering::SeqCst);
    std::mem::take(&mut *EVENTS.lock().unwrap())
}

#[test]
fn drop_and_temporaries_zeroize_all_secret_buffers() {
    // Warm up the process-global public shared-matrix cache (`A_1..A_6`) once outside recording
    // so `from_seed` events reflect only per-key allocations (not one-time public `A_1..A_6` rows).
    drop(SecretKey::from_seed(&[0x01u8; 32]));

    // 1. Key generation: verify ALL 24 temporary secret buffers — `ternary` (1), `Secrets::s` (7),
    //    `Secrets::e` (7), `Movement` concatenation scratch (2), and NTT `v_hat` vectors for
    //    `s_0..s_6` in `Matrix::product` (7) — are volatile-zeroized before free.
    let mut sk_opt = None;
    let kg_events = capture_deallocs(|| {
        sk_opt = Some(SecretKey::from_seed(&[0x42u8; 32]));
    });
    let sk = sk_opt.take().unwrap();

    // Every exclusively-secret keygen buffer size must show at least its exact count of zeroed
    // deallocations and ZERO leaked (non-zero) deallocations:
    //   331_776 B (1): `ternary`
    //     3_072 B (1): `s_0`
    //     4_096 B (1): `s_1`
    //     6_144 B (1): `s_0` NTT `v_hat`
    //     8_192 B (2): `s_1` NTT `v_hat` + `e_7`
    //     9_216 B (4): `s_2..s_5`
    //    18_432 B (4): `s_2..s_5` NTT `v_hat`
    //    24_576 B (1): `e_1`
    //    28_672 B (1): `Movement` concatenation `m0`
    //    36_864 B (5): `s_6` + `e_2..e_5`
    //    46_080 B (1): `Movement` concatenation `m1`
    for (name, sz, min_zeroed) in [
        ("ternary", 331_776usize, 1usize),
        ("s_0", 3_072, 1),
        ("s_1", 4_096, 1),
        ("s_0 v_hat", 6_144, 1),
        ("s_1 v_hat + e_7", 8_192, 2),
        ("s_2..s_5", 9_216, 4),
        ("s_2..s_5 v_hat", 18_432, 4),
        ("e_1", 24_576, 1),
        ("Movement.m0", 28_672, 1),
        ("s_6 + e_2..e_5", 36_864, 5),
        ("Movement.m1", 46_080, 1),
    ] {
        let zeroed = kg_events
            .iter()
            .filter(|&&(s, nz)| s == sz && nz == 0)
            .count();
        let leaked = kg_events
            .iter()
            .filter(|&&(s, nz)| s == sz && nz > 0)
            .count();
        assert!(
            zeroed >= min_zeroed,
            "expected at least {min_zeroed} zeroed {sz}-byte {name} secret buffer(s), saw {zeroed}; events={kg_events:?}"
        );
        assert_eq!(
            leaked, 0,
            "{sz}-byte {name} secret buffer freed with non-zero bytes! events={kg_events:?}"
        );
    }
    // `73_728` B is shared with non-secret public `t_2..t_5` / `A_7` row buffers, so verify BOTH
    // `s_6` NTT `v_hat` AND `e_6` (2 distinct buffers) are freed completely zeroed.
    let zeroed_73728 = kg_events
        .iter()
        .filter(|&&(s, nz)| s == 73_728 && nz == 0)
        .count();
    assert!(
        zeroed_73728 >= 2,
        "expected both 73,728 B secret buffers (s_6 NTT v_hat and e_6) to be zeroized before free, saw {zeroed_73728}; events={kg_events:?}"
    );

    // 2. Proving: verify ALL key proving secret buffers — `coin_buf` (614,400 B), `z_draws`
    //    (152,576 B), `State` masks (`m0`: 28,672 B, `m1`: 46,080 B), and `BatchInput` NTT buffers
    //    (`input_fan`: 163,840 B, `input7`: 606,208 B) — are freed with 0 non-zero bytes!
    let prove_events = capture_deallocs(|| {
        let proof = sk.prove(b"drop-erasure-test", &[0x11u8; 32]).unwrap();
        assert!(sk.public_key().verify(b"drop-erasure-test", &proof).is_ok());
    });
    for (name, expected_size) in [
        ("coin_buf", 614_400usize),
        ("z_draws", 152_576),
        ("state.m0", 28_672),
        ("state.m1", 46_080),
        ("BatchInput(fan)", 163_840),
        ("BatchInput(layer7)", 606_208),
    ] {
        assert!(
            prove_events
                .iter()
                .any(|&(sz, nz)| sz == expected_size && nz == 0),
            "expected {name} ({expected_size} B) to be volatile-zeroized before free; events={prove_events:?}"
        );
        let leaked = prove_events
            .iter()
            .filter(|&&(sz, nz)| sz == expected_size && nz > 0)
            .count();
        assert_eq!(
            leaked, 0,
            "{name} ({expected_size} B) freed with non-zero bytes!"
        );
    }

    // 3. Dropping `SecretKey` (AUTOMATIC `Drop::drop`, NO manual `erase()` call!):
    //    Verify `k` (36,864 B), `z_ext` (6,144 B), `m0_ext` (57,344 B), `m1_ext` (92,160 B)
    //    are ALL freed with 0 non-zero bytes!
    let drop_events = capture_deallocs(|| {
        drop(sk);
    });
    for expected_size in [36_864usize, 6_144, 57_344, 92_160] {
        assert!(
            drop_events
                .iter()
                .any(|&(sz, nz)| sz == expected_size && nz == 0),
            "SecretKey heap secret buffer (size {expected_size}) was NOT zeroized on automatic Drop! events={drop_events:?}"
        );
        assert!(
            !drop_events
                .iter()
                .any(|&(sz, nz)| sz == expected_size && nz > 0),
            "SecretKey heap secret buffer (size {expected_size}) leaked non-zero bytes on Drop!"
        );
    }
}
