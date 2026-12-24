//! Verifies that `vrf_primitives::secret::erase` writes zeros that survive release optimisation.
//!
//! On Linux, reads raw stack memory through `/proc/self/mem`.
//! Cross-platform (macOS & Linux), verifies volatile writes on a live stack buffer and inside a
//! `Drop` implementation via `MaybeUninit` + `ptr::drop_in_place` (Miri Stacked-Borrows clean).

#![allow(unsafe_code)]

use std::hint::black_box;
use std::mem::MaybeUninit;

#[cfg(target_os = "linux")]
#[inline(never)]
fn erased_on_the_stack() -> u64 {
    let mut values = [u64::MAX; 4096];
    let at = black_box(values.as_mut_ptr()) as u64;
    vrf_primitives::secret::erase(&mut values);
    at
}

#[cfg(target_os = "linux")]
#[test]
fn the_writes_are_kept() {
    use std::fs::File;
    use std::os::unix::fs::FileExt;

    let (memory, mut left) = (File::open("/proc/self/mem").unwrap(), [1; 1024]);
    memory
        .read_exact_at(&mut left, erased_on_the_stack())
        .unwrap();
    assert_eq!(left, [0; 1024]);
}

struct GuardedSecret {
    bytes: [u8; 64],
}

impl Drop for GuardedSecret {
    #[inline(never)]
    fn drop(&mut self) {
        vrf_primitives::secret::erase(&mut self.bytes);
    }
}

#[test]
fn erase_writes_survive_drop_cross_platform() {
    let mut slot = MaybeUninit::new(GuardedSecret { bytes: [0xA5; 64] });
    // Derive a single mutable raw pointer from `slot` and use it for both `drop_in_place` and
    // post-drop volatile inspection so Stacked Borrows / Tree Borrows stay valid under Miri.
    let raw = slot.as_mut_ptr();
    // SAFETY: `slot` is initialized and live on the stack; `raw` is exclusively owned here.
    unsafe {
        assert!(black_box(&(*raw).bytes).iter().all(|&b| b == 0xA5));
        std::ptr::drop_in_place(raw);
        let byte_ptr = raw.cast::<u8>();
        for i in 0..64 {
            assert_eq!(
                std::ptr::read_volatile(byte_ptr.add(i)),
                0,
                "byte {i} was not erased on drop"
            );
        }
    }
}
