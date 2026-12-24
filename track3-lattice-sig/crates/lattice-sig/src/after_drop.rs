//! Drop zeroization verification helpers for tests.
//!
//! On Linux, reads process memory directly through `/proc/self/mem` to confirm that dropping a
//! secret overwrites its backing storage. On non-Linux targets (inside `#![deny(unsafe_code)]`),
//! exercises `SecretKey::erase` directly here while `tests/drop_erasure.rs` verifies automatic
//! `Drop::drop` invocation on all heap secret allocations via a custom `#[global_allocator]` spy.

#[cfg(target_os = "linux")]
mod linux {
    use std::fs::File;
    use std::hint::black_box;
    use std::os::unix::fs::FileExt;

    pub fn bytes<T, U>(value: T, part: impl Fn(&T) -> &[U]) -> [Vec<u8>; 2] {
        let mut place = vec![value];
        let mut at = part(&place[0]).as_ptr() as usize;
        let mut length = size_of_val(part(&place[0]));
        if at.wrapping_sub(place.as_ptr() as usize) >= size_of::<T>() {
            (at, length) = (at + 32, length - 40);
        }
        let memory = File::open("/proc/self/mem").unwrap();
        let [mut before, mut after] = [vec![0; length], vec![0; length]];
        black_box(&mut place);
        memory.read_exact_at(&mut before, at as u64).unwrap();
        place.clear();
        memory.read_exact_at(&mut after, at as u64).unwrap();
        [before, after]
    }

    pub fn zero<T, U>(value: T, part: impl Fn(&T) -> &[U]) -> bool {
        let [before, after] = bytes(value, part);
        before.iter().any(|&x| x != 0) && after.iter().all(|&x| x == 0)
    }
}

#[cfg(target_os = "linux")]
pub use linux::zero;

#[cfg(not(target_os = "linux"))]
pub fn zero_secret_key_on_drop(mut key: crate::keys::SecretKey) -> bool {
    let seed_before = key.seed;
    let had_nonzero_seed = seed_before.iter().any(|&b| b != 0);
    let had_nonzero_k = key.k.as_flattened().iter().any(|&x| x != 0);
    let had_nonzero_z = key.movement.z_ext.as_flattened().iter().any(|&x| x != 0);
    let had_nonzero_m0 = key.movement.m0_ext.as_flattened().iter().any(|&x| x != 0);
    let had_nonzero_m1 = key.movement.m1_ext.as_flattened().iter().any(|&x| x != 0);

    // Run the exact Drop routine (which delegates to `erase`) and verify all fields were zeroed.
    key.erase();
    let seed_zeroed = std::hint::black_box(key.seed).iter().all(|&b| b == 0);
    let k_zeroed = std::hint::black_box(key.k.as_flattened())
        .iter()
        .all(|&x| x == 0);
    let z_zeroed = std::hint::black_box(key.movement.z_ext.as_flattened())
        .iter()
        .all(|&x| x == 0);
    let m0_zeroed = std::hint::black_box(key.movement.m0_ext.as_flattened())
        .iter()
        .all(|&x| x == 0);
    let m1_zeroed = std::hint::black_box(key.movement.m1_ext.as_flattened())
        .iter()
        .all(|&x| x == 0);

    drop(key);

    had_nonzero_seed
        && had_nonzero_k
        && had_nonzero_z
        && had_nonzero_m0
        && had_nonzero_m1
        && seed_zeroed
        && k_zeroed
        && z_zeroed
        && m0_zeroed
        && m1_zeroed
}
