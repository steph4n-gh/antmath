//! Calls of free beside blocks that hold secrets, as an adapter for tools/ct at the root of the repository. allocator.sh
//! adds this file to a copy of the crate, as a child of frodo::buf. It relies on the layout of glibc's heap, without the
//! cache of small blocks (time.sh), and returns 1 if two blocks are not neighbours.
#![allow(static_mut_refs)]
use super::{HEAD, Heap, TAIL};
use crate::frodo::{DecapsulationKey, FRODO_640_AES};
use core::ptr::null_mut;
use core::slice::{from_raw_parts, from_raw_parts_mut};
use std::ffi::{c_char, c_void};
use std::hint::black_box;

mod ct;
use ct::{Lib, Op};

type Block = *mut c_void;
unsafe extern "C" {
    fn malloc(len: usize) -> Block;
    fn realloc(block: Block, len: usize) -> Block;
    fn free(block: Block);
}

/// Bytes of the public blocks, and from the start of one to the start of the next.
const LEN: usize = 2048;
const STEP: usize = LEN + 16;
/// Blocks freed in the same call, each of which merges with a free neighbour.
const OTHERS: usize = 8;
const ROOM: usize = 1 << 22;

static mut MAPPED: usize = 0;
static mut STORED: Vec<u8> = Vec::new();
static mut HELD: (Option<Heap>, Option<DecapsulationKey>, [Block; OTHERS + 2]) = (None, None, [null_mut(); OTHERS + 2]);
static mut STATE: u64 = 1;
static mut TRIES: usize = 0;

fn get(len: usize) -> Block {
    black_box(unsafe { malloc(len) })
}

/// The input in place of the first bytes of a stored key. A word that ends with add5 becomes an address in this process,
/// and one that ends with add6 the same with other bits above the 48 of an address.
unsafe extern "C" fn prepare(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
    let (work, n) = (unsafe { from_raw_parts_mut(work, op.work_len) }, op.out_len);
    work.copy_from_slice(unsafe { &STORED[..op.work_len] });
    for (to, from) in work.as_chunks_mut().0.iter_mut().zip(unsafe { from_raw_parts(inputs, n) }.as_chunks().0) {
        let x = u64::from_le_bytes(*from);
        let address = (unsafe { MAPPED } + x as usize % (ROOM - 64)) as u64 & !15;
        *to = match x >> 48 {
            0xadd5 => address,
            0xadd6 => address | (0x1234 + (x >> 32 & 0xfff)) << 48,
            _ => x,
        }
        .to_le_bytes();
    }
    unsafe { secret.write_bytes(1, n) };
}

/// Frees what the call before left, and returns pairs of a block and its neighbour on the given side.
unsafe fn begin(after: bool) -> [(Block, Block); OTHERS] {
    unsafe {
        (HELD.0, HELD.1) = (None, None);
        HELD.2.iter_mut().for_each(|b| free(core::mem::replace(b, null_mut())));
        core::array::from_fn(|i| {
            let (a, b) = (get(LEN), get(LEN));
            HELD.2[i] = get(LEN);
            if after { (a, b) } else { (b, a) }
        })
    }
}

/// Fills the gaps in the heap, so that new blocks follow one another. False after many tries.
unsafe fn close_gaps() -> bool {
    unsafe {
        HELD.2.fill(null_mut());
        let end = get(1 << 20);
        for len in [32768, 8192, LEN, 1024, 64, 24] {
            while get(len) < end {}
        }
        TRIES += 1;
        TRIES < 20
    }
}

/// Frees the neighbours, and then, timed, the other blocks and target at a place among them that the input does not decide.
unsafe fn timed(pairs: [(Block, Block); OTHERS], target: Block) {
    unsafe {
        let mut blocks = [target; OTHERS + 1];
        for (i, (block, neighbour)) in pairs.into_iter().enumerate() {
            blocks[i] = block;
            free(neighbour);
        }
        STATE = STATE.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        blocks.swap(OTHERS, (STATE >> 33) as usize % (OTHERS + 1));
        let blocks = black_box(blocks);
        ct::ct_mark();
        blocks.into_iter().for_each(|b| free(b));
    }
}

/// The block before a loaded key.
unsafe extern "C" fn key(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    unsafe {
        let (pairs, before) = (begin(true), get(LEN));
        let key = DecapsulationKey::from_bytes(&FRODO_640_AES, from_raw_parts(work, op.work_len)).unwrap();
        if key.expose_bytes().as_ptr().addr() != before.addr() + STEP + HEAD {
            core::mem::forget(key);
            return if close_gaps() { self::key(op, out, work) } else { 1 };
        }
        out.copy_from(work, op.out_len);
        HELD.1 = Some(key);
        timed(pairs, before);
        0
    }
}

/// The block before a Heap of op.len bytes that begins with the input, or the block after it if BEFORE is false.
/// In that case the last word of the input is subtracted from the address of the block, so that the allocator, which
/// subtracts the stored word, arrives at the word of the input.
unsafe extern "C" fn heap<const BEFORE: bool>(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    unsafe {
        let (n, all) = (op.out_len, HEAD + op.len + TAIL);
        let step = (all + 23) & !15;
        let (pairs, before, gap) = (begin(BEFORE), get(LEN), get(step + LEN));
        HELD.2[OTHERS] = get(LEN);
        let gap = black_box(realloc(gap, all));
        let after = get(LEN);
        free(gap);
        let mut heap = Heap::new(op.len);
        let at = heap.v.as_ptr().addr();
        if at != before.addr() + STEP || at + step != after.addr() {
            core::mem::forget(heap);
            return if close_gaps() { self::heap::<BEFORE>(op, out, work) } else { 1 };
        }
        let bytes = heap.bytes_mut();
        bytes[..n].copy_from_slice(from_raw_parts(work, n));
        if !BEFORE {
            let last = bytes.last_chunk_mut().unwrap();
            *last = (after.addr() as u64 - 16).wrapping_sub(u64::from_le_bytes(*last)).to_le_bytes();
        }
        out.copy_from(work, n);
        HELD.0 = Some(heap);
        HELD.2[OTHERS + 1] = if BEFORE { after } else { before };
        timed(pairs, if BEFORE { before } else { after });
        0
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ct_open(_: *const c_char) -> Option<&'static Lib> {
    let key = DecapsulationKey::generate(&FRODO_640_AES).ok()?;
    unsafe { (STORED, MAPPED) = (key.expose_bytes().to_vec(), vec![1u8; ROOM].leak().as_ptr().addr()) };
    let ops = vec![
        Op::new(c"640", c"before_key", c"Words:16", 16, self::key).prepared(key.expose_bytes().len(), prepare),
        Op::new(c"976", c"before_secret", c"Words:24", 24, heap::<true>).prepared(24, prepare).len(24),
        Op::new(c"976", c"after_secret", c"Words:24", 24, heap::<false>).prepared(24, prepare).len(24),
        Op::new(c"640", c"before_buffer", c"Words:32", 32, heap::<true>).prepared(32, prepare).len(4096),
    ];
    Some(Box::leak(Box::new(Lib::new(if HEAD == 0 { c"bare" } else { c"padded" }, ops.leak()))))
}
