//! Integration test verifying that `Drop` for both `PaddedSecretBuf` and `PaddedSecretBox<T>`
//! volatile-zeroizes all secret bytes *before* handing the allocation back to `dealloc`, while
//! keeping head and tail poison guard zones (`0x55`) intact through deallocation.
//!
//! Uses a custom `#[global_allocator]` wrapping `System` so memory is inspected strictly before
//! `System.dealloc` (zero undefined behavior).

use padded_secret::{PaddedSecretBox, PaddedSecretBuf, HEAD_GUARD, POISON_BYTE, TAIL_GUARD};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Mutex;

struct InspectingAlloc;

struct LastDealloc {
    ptr: usize,
    bytes: Vec<u8>,
}

static WATCH_PTR: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static CAPTURED: Mutex<Option<LastDealloc>> = Mutex::new(None);
static TEST_LOCK: Mutex<()> = Mutex::new(());

#[global_allocator]
static GLOBAL: InspectingAlloc = InspectingAlloc;

unsafe impl GlobalAlloc for InspectingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let target = WATCH_PTR.load(std::sync::atomic::Ordering::SeqCst);
        if target != 0 && ptr as usize == target {
            // SAFETY: `ptr` has not yet been freed and owns `layout.size()` bytes.
            let slice = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            let snapshot = slice.to_vec();
            WATCH_PTR.store(0, std::sync::atomic::Ordering::SeqCst);
            if let Ok(mut slot) = CAPTURED.lock() {
                *slot = Some(LastDealloc {
                    ptr: ptr as usize,
                    bytes: snapshot,
                });
            }
        }
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[test]
fn drop_zeroizes_padded_secret_buf_before_dealloc() {
    let _serial = TEST_LOCK.lock().unwrap();
    let secret = [0xA5u8; 64];
    let buf = PaddedSecretBuf::from_slice(&secret);
    let alloc_ptr = buf.alloc_ptr() as usize;
    let alloc_len = buf.alloc_len();

    WATCH_PTR.store(alloc_ptr, std::sync::atomic::Ordering::SeqCst);
    drop(buf);

    let cap = CAPTURED
        .lock()
        .unwrap()
        .take()
        .expect("dealloc must have been intercepted for PaddedSecretBuf");
    assert_eq!(cap.ptr, alloc_ptr);
    assert_eq!(cap.bytes.len(), alloc_len);

    // Head guard intact as 0x55
    assert!(cap.bytes[..HEAD_GUARD].iter().all(|&b| b == POISON_BYTE));
    // Secret payload completely zeroized prior to dealloc
    assert!(
        cap.bytes[HEAD_GUARD..HEAD_GUARD + secret.len()]
            .iter()
            .all(|&b| b == 0),
        "secret payload bytes were not zeroized on Drop!"
    );
    // Tail guard intact as 0x55
    let tail = &cap.bytes[HEAD_GUARD + secret.len()..];
    assert!(tail.len() >= TAIL_GUARD);
    assert!(tail.iter().all(|&b| b == POISON_BYTE));
}

#[test]
fn drop_zeroizes_padded_secret_box_before_dealloc() {
    let _serial = TEST_LOCK.lock().unwrap();
    let key = [0x5Au8; 48];
    let boxed = PaddedSecretBox::new(key);
    let alloc_ptr = boxed.alloc_ptr() as usize;
    let data_offset = boxed.data_ptr() as usize - alloc_ptr;
    let alloc_len = boxed.alloc_len();

    WATCH_PTR.store(alloc_ptr, std::sync::atomic::Ordering::SeqCst);
    drop(boxed);

    let cap = CAPTURED
        .lock()
        .unwrap()
        .take()
        .expect("dealloc must have been intercepted for PaddedSecretBox");
    assert_eq!(cap.ptr, alloc_ptr);
    assert_eq!(cap.bytes.len(), alloc_len);

    assert!(data_offset >= HEAD_GUARD);
    assert!(cap.bytes[..data_offset].iter().all(|&b| b == POISON_BYTE));
    assert!(
        cap.bytes[data_offset..data_offset + key.len()]
            .iter()
            .all(|&b| b == 0),
        "PaddedSecretBox payload bytes were not zeroized on Drop!"
    );
    let tail = &cap.bytes[data_offset + key.len()..];
    assert!(tail.len() >= TAIL_GUARD);
    assert!(tail.iter().all(|&b| b == POISON_BYTE));
}

#[test]
fn from_vec_zeroizes_spare_capacity_before_dealloc() {
    let _serial = TEST_LOCK.lock().unwrap();
    let mut v = vec![0xDEu8; 64];
    v.truncate(32);
    let vec_ptr = v.as_ptr() as usize;
    let vec_cap = v.capacity();

    WATCH_PTR.store(vec_ptr, std::sync::atomic::Ordering::SeqCst);
    let buf = PaddedSecretBuf::from_vec(v);

    let cap = CAPTURED
        .lock()
        .unwrap()
        .take()
        .expect("dealloc must have been intercepted for source Vec");
    assert_eq!(cap.ptr, vec_ptr);
    assert_eq!(cap.bytes.len(), vec_cap);
    assert!(
        cap.bytes.iter().all(|&b| b == 0),
        "Vec spare capacity (len..capacity) was NOT zeroized before dealloc!"
    );
    assert_eq!(buf.as_slice(), &[0xDEu8; 32]);
    assert!(buf.verify_guards());
}
