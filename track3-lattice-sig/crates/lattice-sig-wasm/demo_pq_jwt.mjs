// Zero-dependency Node.js / Bun live PQ-JWT verification against compiled wasm32 lattice-sig.
//
// Verifies:
//   1. Protocol v2 keygen, 10 randomized PQ-JWT sign/verify cycles, strict RFC 4648 §3.5
//      canonical base64url, and negative checks (tampered payload, flipped bit, wrong key,
//      non-canonical base64url trailing pad bits).
//   2. Monotonic non-aliasing handles (`keygen -> free_sk -> keygen` never reuses handles).
//   3. Zero shadow-stack & heap residue after immediate `keygen([0x00, 0x42, ...]) -> dealloc ->
//      free_sk` (NO `sign`): scans the entire WASM linear memory for all 8/31/32-byte windows of
//      `seed`, plus `Movement.norm`, `Movement.decay_norm`, and `sk.k` chunks wiped by `free_sk`.
//   4. Trap-safe lock-free WASM storage under OOM (`memory.grow` to ceiling -> `sign` traps ->
//      `free_sk` STILL succeeds and wipes the secret key).
//   5. Host JS secret `Uint8Array` scrubbing (`.fill(0)` immediately after copying into WASM).
//
// Usage:
//   cargo build -p lattice-sig-wasm --target wasm32-unknown-unknown --release
//   node crates/lattice-sig-wasm/demo_pq_jwt.mjs
//   bun  crates/lattice-sig-wasm/demo_pq_jwt.mjs

import { readFileSync } from "node:fs";
import { createHash, webcrypto } from "node:crypto";
import { fileURLToPath } from "node:url";
import { dirname, resolve } from "node:path";

const cryptoObj = globalThis.crypto ?? webcrypto;
const __dirname = dirname(fileURLToPath(import.meta.url));
const wasmPath =
  process.argv[2] ??
  resolve(__dirname, "../../target/wasm32-unknown-unknown/release/lattice_sig_wasm.wasm");

const B64URL = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const B64REV = new Int16Array(128).fill(-1);
for (let i = 0; i < B64URL.length; i++) {
  B64REV[B64URL.charCodeAt(i)] = i;
}

function b64urlEncode(bytes) {
  let out = "";
  let i = 0;
  for (; i + 3 <= bytes.length; i += 3) {
    const n = (bytes[i] << 16) | (bytes[i + 1] << 8) | bytes[i + 2];
    out +=
      B64URL[(n >> 18) & 63] +
      B64URL[(n >> 12) & 63] +
      B64URL[(n >> 6) & 63] +
      B64URL[n & 63];
  }
  const rem = bytes.length - i;
  if (rem === 1) {
    const n = bytes[i] << 16;
    out += B64URL[(n >> 18) & 63] + B64URL[(n >> 12) & 63];
  } else if (rem === 2) {
    const n = (bytes[i] << 16) | (bytes[i + 1] << 8);
    out +=
      B64URL[(n >> 18) & 63] +
      B64URL[(n >> 12) & 63] +
      B64URL[(n >> 6) & 63];
  }
  return out;
}

// Strict RFC 4648 §3.5 canonical base64url decoder (rejects len % 4 == 1 & non-zero trailing bits).
function b64urlDecodeStrict(str) {
  if (str.length % 4 === 1) {
    throw new Error("invalid base64url length (len % 4 == 1)");
  }
  const out = new Uint8Array(Math.floor((str.length * 3) / 4));
  let outPos = 0;
  let buf = 0;
  let bits = 0;
  for (let i = 0; i < str.length; i++) {
    const code = str.charCodeAt(i);
    const val = code < 128 ? B64REV[code] : -1;
    if (val < 0) {
      throw new Error(`invalid base64url char at ${i}`);
    }
    buf = (buf << 6) | val;
    bits += 6;
    if (bits >= 8) {
      bits -= 8;
      out[outPos++] = (buf >> bits) & 0xff;
    }
  }
  if (bits > 0 && (buf & ((1 << bits) - 1)) !== 0) {
    throw new Error("non-canonical base64url trailing pad bits");
  }
  return out.subarray(0, outPos);
}

function hex(bytes) {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function findOccurrences(haystack, needle) {
  const hits = [];
  outer: for (let i = 0; i <= haystack.length - needle.length; i++) {
    if (haystack[i] !== needle[0]) continue;
    for (let j = 1; j < needle.length; j++) {
      if (haystack[i + j] !== needle[j]) continue outer;
    }
    hits.push(i);
  }
  return hits;
}

function countOccurrences(haystack, needle) {
  return findOccurrences(haystack, needle).length;
}

function sha256Hex(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

const runtimeName =
  typeof Bun !== "undefined" ? `Bun ${Bun.version}` : `Node.js ${process.version}`;
const wasmBytes = readFileSync(wasmPath);

async function instantiate() {
  const { instance } = await WebAssembly.instantiate(wasmBytes, {});
  const wasm = instance.exports;
  const memView = () => new Uint8Array(wasm.memory.buffer);
  function withWasmBuf(bytesOrLen, fn, { scrubHost = false } = {}) {
    const isBytes = bytesOrLen instanceof Uint8Array;
    const len = isBytes ? bytesOrLen.length : bytesOrLen;
    let ptr = 0;
    try {
      ptr = len === 0 ? 0 : wasm.alloc(len);
      if (len > 0) {
        assert(ptr !== 0, `wasm.alloc(${len}) returned null`);
        if (isBytes) {
          memView().set(bytesOrLen, ptr);
          if (scrubHost) {
            bytesOrLen.fill(0);
          }
        }
      }
      return fn(ptr, len);
    } finally {
      if (isBytes && scrubHost) {
        bytesOrLen.fill(0);
      }
      if (ptr !== 0) {
        wasm.dealloc(ptr, len);
      }
    }
  }
  function backendName() {
    return withWasmBuf(64, (ptr, cap) => {
      const n = wasm.backend_name(ptr, cap);
      assert(n > 0 && n <= cap, `backend_name failed (${n})`);
      return dec.decode(memView().subarray(ptr, ptr + n));
    });
  }
  return { wasm, memView, withWasmBuf, backendName };
}

const enc = new TextEncoder();
const dec = new TextDecoder("utf-8", { fatal: true });

console.log(
  `=== Live WebAssembly (wasm32-unknown-unknown) PQ-JWT Suite (${runtimeName}) ===`
);
console.log(
  `WASM binary : ${wasmPath} (${wasmBytes.length.toLocaleString()} B = ${(
    wasmBytes.length / 1024
  ).toFixed(1)} KiB)`
);

// =========================================================================
// Security Probe A: Immediate keygen([0x00, 0x42, ...]) -> dealloc -> free_sk
// (NO sign!) — verifies ZERO shadow-stack OR heap residue of seed (all 8/31/32 B
// windows), Movement.norm, Movement.decay_norm, and sk.k across ALL linear memory!
// =========================================================================
{
  const { wasm, memView, withWasmBuf } = await instantiate();
  const probeSeed = new Uint8Array(32);
  cryptoObj.getRandomValues(probeSeed);
  probeSeed[0] = 0x00; // Explicitly test leading-zero seed byte (Astra-H1 edge case).
  probeSeed[1] = 0x42;
  const seedCopyForScan = probeSeed.slice();
  let memBeforeFree = null;
  const wipedBoxChunks16 = [];
  const wipedHeapChunks64 = [];
  let sk = 0;
  let sk2 = 0;

  try {
    sk = withWasmBuf(probeSeed, (p) => wasm.keygen(p), { scrubHost: true });
    assert(sk === 1, `expected first monotonic handle 1, got ${sk}`);
    assert(probeSeed.every((b) => b === 0), "host probeSeed must be scrubbed after copy");

    // Snapshot ALL linear memory immediately before free_sk (NO sign called!).
    memBeforeFree = memView().slice();
    const seedHitsBefore = findOccurrences(memBeforeFree, seedCopyForScan);
    assert(
      seedHitsBefore.length === 1,
      `expected exactly 1 occurrence of seed (live Box only, 0 on shadow stack!) before free_sk, found ${seedHitsBefore.length}`
    );
    // Every 8-byte slice of seed must appear ONLY once (no partial shadow-stack residue even while live!).
    for (let off = 0; off <= 24; off += 8) {
      const slice8 = seedCopyForScan.subarray(off, off + 8);
      const hits8 = countOccurrences(memBeforeFree, slice8);
      assert(
        hits8 === 1,
        `expected exactly 1 occurrence of seed[${off}..${off + 8}] before free_sk (0 shadow-stack copies), found ${hits8}`
      );
    }

    // Now free_sk immediately (still NO sign!) and snapshot ALL linear memory after.
    const freedSk1 = sk;
    assert(wasm.free_sk(freedSk1) === 0, "immediate free_sk failed");
    sk = 0;
    const memAfterFree = memView();

    // Check ALL 8-byte, 31-byte, and 32-byte windows of seed: MUST be 0 hits everywhere!
    for (let off = 0; off <= 24; off++) {
      assert(
        countOccurrences(memAfterFree, seedCopyForScan.subarray(off, off + 8)) === 0,
        `found surviving 8-byte seed window [${off}..${off + 8}] after immediate free_sk!`
      );
    }
    assert(
      countOccurrences(memAfterFree, seedCopyForScan.subarray(0, 31)) === 0,
      "found surviving 31-byte seed[0..31] after immediate free_sk!"
    );
    assert(
      countOccurrences(memAfterFree, seedCopyForScan.subarray(1, 32)) === 0,
      "found surviving 31-byte seed[1..32] after immediate free_sk!"
    );
    assert(
      countOccurrences(memAfterFree, seedCopyForScan) === 0,
      "found surviving 32-byte seed after immediate free_sk!"
    );

    // Locate wiped secret chunks across WASM linear memory:
    //   1. Secret region of Box<SecretKey> at 8 B stride (`seed` at +0, `Movement.decay_norm`
    //      at +2080, `Movement.norm` at +2096; stops before public `PublicKey.hash` / `pk_hash` at +2155)
    //   2. Wiped heap polynomial vectors (`sk.k`, `z_ext`, `m0_ext`, `m1_ext` — ~192 KiB of small-int /
    //      ternary `i32`s) sampled at 4 KiB stride in 64 B chunks
    // and confirm NONE linger anywhere in linear memory after `free_sk`!
    const seedAddr = seedHitsBefore[0];
    const boxStart = Math.max(0, seedAddr - 64);
    const boxEnd = Math.min(memBeforeFree.length - 16, seedAddr + 2128);
    for (let a = boxStart; a <= boxEnd; a += 8) {
      let allZeroAfter = true;
      let nonZeroBefore = 0;
      const distinctBytes = new Set();
      for (let k = 0; k < 16; k++) {
        if (memAfterFree[a + k] !== 0) {
          allZeroAfter = false;
          break;
        }
        const b = memBeforeFree[a + k];
        if (b !== 0) nonZeroBefore++;
        distinctBytes.add(b);
      }
      if (allZeroAfter && nonZeroBefore >= 8 && distinctBytes.size >= 7) {
        wipedBoxChunks16.push(memBeforeFree.subarray(a, a + 16).slice());
      }
    }
    for (let a = 0; a <= memBeforeFree.length - 64; a += 4096) {
      let allZeroAfter = true;
      let nonZeroBefore = 0;
      for (let k = 0; k < 64; k++) {
        if (memAfterFree[a + k] !== 0) {
          allZeroAfter = false;
          break;
        }
        if (memBeforeFree[a + k] !== 0) nonZeroBefore++;
      }
      if (allZeroAfter && nonZeroBefore >= 16) {
        wipedHeapChunks64.push(memBeforeFree.subarray(a, a + 64).slice());
      }
    }
    // Scrub the full 8+ MiB host snapshot immediately so no secret bytes remain in host JS memory!
    memBeforeFree.fill(0);

    assert(
      wipedBoxChunks16.length >= 6 && wipedHeapChunks64.length >= 20,
      `expected >= 6 wiped Box 16B blocks and >= 20 wiped heap 64B poly blocks, found box=${wipedBoxChunks16.length}, heap=${wipedHeapChunks64.length}`
    );
    for (let idx = 0; idx < wipedBoxChunks16.length; idx++) {
      const chunk16 = wipedBoxChunks16[idx];
      assert(
        countOccurrences(memAfterFree, chunk16) === 0,
        `found surviving 16B Box secret chunk #${idx} in WASM linear memory after free_sk!`
      );
      chunk16.fill(0);
    }
    for (let idx = 0; idx < wipedHeapChunks64.length; idx++) {
      const chunk64 = wipedHeapChunks64[idx];
      assert(
        countOccurrences(memAfterFree, chunk64) === 0,
        `found surviving 64B heap secret poly chunk #${idx} in WASM linear memory after free_sk!`
      );
      chunk64.fill(0);
    }

    // Monotonic non-aliasing handle check: next keygen MUST return 2 (never reuse 1), and stale 1 fails!
    const seed2 = new Uint8Array(32);
    cryptoObj.getRandomValues(seed2);
    sk2 = withWasmBuf(seed2, (p) => wasm.keygen(p), { scrubHost: true });
    assert(sk2 === 2, `expected monotonic non-aliasing handle 2 after freeing 1, got ${sk2}`);
    const staleKidRc = withWasmBuf(32, (p) => wasm.key_id(freedSk1, p));
    assert(staleKidRc === -2, `expected ERR_INVALID_HANDLE (-2) for stale key_id(1), got ${staleKidRc}`);
    assert(wasm.free_sk(freedSk1) === -2, "stale double free_sk(1) must return ERR_INVALID_HANDLE (-2)");
    assert(wasm.free_sk(sk2) === 0, "free_sk(2) failed");
    sk2 = 0;

    console.log(
      `Security Probe A (immediate keygen->free_sk shadow-stack/heap scrub & monotonic handles): PASS (0 residue across ${wipedBoxChunks16.length} Box 16B + ${wipedHeapChunks64.length} heap 64B wiped secret blocks)`
    );
  } finally {
    if (sk) wasm.free_sk(sk);
    if (sk2) wasm.free_sk(sk2);
    probeSeed.fill(0);
    seedCopyForScan.fill(0);
    if (memBeforeFree !== null) memBeforeFree.fill(0);
    for (const c of wipedBoxChunks16) c.fill(0);
    for (const c of wipedHeapChunks64) c.fill(0);
  }
}

// =========================================================================
// Security Probe B: Trap-safe WASM storage under OOM (Adv2-M2 / Astra-M1)
// Exhaust linear memory -> sign() traps -> free_sk(sk) STILL succeeds & wipes seed!
// =========================================================================
{
  const { wasm, memView, withWasmBuf } = await instantiate();
  const oomSeed = new Uint8Array(32);
  cryptoObj.getRandomValues(oomSeed);
  const oomSeedScan = oomSeed.slice();
  const oomRng = new Uint8Array(32);
  cryptoObj.getRandomValues(oomRng);
  const oomRngScan = oomRng.slice();
  let sk = 0;
  let msgPtr = 0;
  let rngPtr = 0;
  let sigPtr = 0;
  const maxSigLenB = wasm.max_sig_len();
  try {
    sk = withWasmBuf(oomSeed, (p) => wasm.keygen(p), { scrubHost: true });
    assert(sk === 1, `OOM probe keygen failed (${sk})`);

    // Pre-allocate small msg/rng/sig buffers before pushing memory to its ceiling.
    msgPtr = wasm.alloc(16);
    rngPtr = wasm.alloc(32);
    sigPtr = wasm.alloc(maxSigLenB);
    assert(msgPtr !== 0 && rngPtr !== 0 && sigPtr !== 0, "OOM probe pre-alloc failed");
    memView().set(oomRng, rngPtr);
    oomRng.fill(0);

    // Record pre-grow high-water mark (8.125 MiB = 8,519,680 B covering the full 1 MiB shadow stack + all
    // pre-grow heap allocations; pages subsequently added via `memory.grow()` are zero-initialized
    // by the WASM engine and remain untouched when OOM traps).
    const preGrowLen = memView().length;
    assert(
      countOccurrences(memView().subarray(0, preGrowLen), oomSeedScan) === 1,
      "OOM probe expected exactly 1 live seed hit before trap"
    );
    assert(
      countOccurrences(memView().subarray(0, preGrowLen), oomRngScan) === 1,
      "OOM probe expected exactly 1 live rng hit before trap"
    );

    // Grow WASM linear memory to the runtime ceiling (exponentially then by 1 page) so `sign`'s
    // HashedInput/coin_buf/ExpandScratch allocation cannot grow and MUST trap!
    let step = 4096;
    while (step >= 1) {
      try {
        const prev = wasm.memory.grow(step);
        if (prev === -1) {
          step >>= 1;
        }
      } catch {
        step >>= 1;
      }
    }
    let trapped = false;
    try {
      wasm.sign(sk, msgPtr, 16, rngPtr, sigPtr, maxSigLenB);
    } catch (err) {
      trapped = err instanceof WebAssembly.RuntimeError;
    }
    assert(trapped, "expected WebAssembly.RuntimeError OOM trap during sign() at memory ceiling");

    // Critical test: lock-free TableStore MUST NOT deadlock after trap; free_sk + dealloc(rng) MUST succeed & wipe!
    const freeRc = wasm.free_sk(sk);
    assert(freeRc === 0, `free_sk(sk) failed after OOM trap (rc=${freeRc})`);
    sk = 0;
    wasm.dealloc(rngPtr, 32);
    rngPtr = 0;
    wasm.dealloc(msgPtr, 16);
    msgPtr = 0;
    wasm.dealloc(sigPtr, maxSigLenB);
    sigPtr = 0;
    assert(
      countOccurrences(memView().subarray(0, preGrowLen), oomSeedScan) === 0,
      "OOM-trapped key seed survived after post-trap free_sk!"
    );
    assert(
      countOccurrences(memView().subarray(0, preGrowLen), oomRngScan) === 0,
      "OOM-trapped signing rng survived after post-trap dealloc(rngPtr, 32)!"
    );
    console.log(
      "Security Probe B (OOM trap inside sign() -> post-trap free_sk() + dealloc(rng) wipe without deadlock): PASS"
    );
  } finally {
    if (sk) wasm.free_sk(sk);
    if (rngPtr) wasm.dealloc(rngPtr, 32);
    if (msgPtr) wasm.dealloc(msgPtr, 16);
    if (sigPtr) wasm.dealloc(sigPtr, maxSigLenB);
    oomSeed.fill(0);
    oomSeedScan.fill(0);
    oomRng.fill(0);
    oomRngScan.fill(0);
  }
}

// =========================================================================
// Parity Probe C: Bit-Exact Deterministic Protocol v2 Vectors (tests/vectors.rs)
// Proves byte-for-byte identical pk, key_id, signatures, and VRF outputs across
// native ARM64, portable wasm32, and wasm-simd128!
// =========================================================================
{
  const { wasm, memView, withWasmBuf, backendName } = await instantiate();
  const backend = backendName();
  assert(
    backend === "portable" || backend === "wasm-simd128",
    `unexpected WASM backend_name: "${backend}"`
  );
  console.log(`Backend     : ${backend}`);

  const vecSeed = Uint8Array.from({ length: 32 }, (_, i) => i);
  let sk = 0;
  let vk = 0;
  try {
  sk = withWasmBuf(vecSeed, (p) => wasm.keygen(p), { scrubHost: true });
  assert(sk === 1, `vector keygen failed (${sk})`);

  const pkWire = withWasmBuf(wasm.pk_byte_len(), (p, cap) => {
    assert(wasm.pk_bytes(sk, p, cap) === cap, "vector pk_bytes failed");
    return memView().slice(p, p + cap);
  });
  assert(
    sha256Hex(pkWire) === "7630b95ca91274a305f6b31f357f117ed7a2a6c142d9302dc8dd46041880ecb8",
    "pinned v2 pk_bytes SHA-256 mismatch!"
  );
  const kidBytes = withWasmBuf(32, (p) => {
    assert(wasm.key_id(sk, p) === 32, "vector key_id failed");
    return memView().slice(p, p + 32);
  });
  assert(
    hex(kidBytes) === "c8ba0bb84713c460ddb7e31f21a3163a6c85d05ad2f76dda09eb67f65b1d2950",
    "pinned v2 key_id mismatch!"
  );
  vk = withWasmBuf(pkWire, (p, l) => wasm.vk_from_bytes(p, l));
  assert(vk === 1, `vector vk_from_bytes failed (${vk})`);

  const V2_VECTORS = [
    {
      msg: "",
      rndByte: 0x00,
      len: 885,
      proofSha256: "0f5754f9579e33f378330a662a11210603f39cba219d8726cf3ce3ef377af093",
      outputHex: "0c966ecf4c74b960f8a1b9751e3852bc9a13a3ca2ca142b2fac0ea6077aeeda6",
    },
    {
      msg: "lattice-sig-v2-vector-1",
      rndByte: 0x01,
      len: 885,
      proofSha256: "6f52ec230cfc3586e92fbd1c5f153bbcb8729fbca4a71ba7cf6e0b32f8e3f211",
      outputHex: "6b2c4dfe57820eba387205bd0624e5b3fc00e93017a82e176331fa276f0e6639",
    },
    {
      msg: "compact post-quantum cached-key token",
      rndByte: 0x42,
      len: 886,
      proofSha256: "21030f2b00bb100618cd12a57c1bdbb228de208b82982004c9b1ccd6329bff62",
      outputHex: "94468963878ed74643dd40c9481479e1c2106fd06b2edb30ea32ebfee5987d54",
    },
  ];

  for (let i = 0; i < V2_VECTORS.length; i++) {
    const v = V2_VECTORS[i];
    const msgBytes = enc.encode(v.msg);
    const rnd = new Uint8Array(32).fill(v.rndByte);
    let sig;
    try {
      sig = withWasmBuf(msgBytes, (mp, ml) =>
        withWasmBuf(
          rnd,
          (rp) =>
            withWasmBuf(wasm.max_sig_len(), (sp, sc) => {
              const n = wasm.sign(sk, mp, ml, rp, sp, sc);
              assert(n === v.len, `vector #${i} len mismatch: got ${n}, expected ${v.len}`);
              return memView().slice(sp, sp + n);
            }),
          { scrubHost: true }
        )
      );
    } finally {
      rnd.fill(0);
    }
    assert(
      sha256Hex(sig) === v.proofSha256,
      `vector #${i} proof SHA-256 mismatch: got ${sha256Hex(sig)}`
    );
    const evalOut = withWasmBuf(msgBytes, (mp, ml) =>
      withWasmBuf(32, (op) => {
        assert(wasm.evaluate(sk, mp, ml, op) === 32, `vector #${i} evaluate failed`);
        return memView().slice(op, op + 32);
      })
    );
    const verifyOut = withWasmBuf(msgBytes, (mp, ml) =>
      withWasmBuf(sig, (sp, sl) =>
        withWasmBuf(32, (op) => {
          assert(wasm.verify(vk, mp, ml, sp, sl, op) === 0, `vector #${i} verify failed`);
          return memView().slice(op, op + 32);
        })
      )
    );
    assert(hex(evalOut) === v.outputHex, `vector #${i} evaluate output mismatch`);
    assert(hex(verifyOut) === v.outputHex, `vector #${i} verify output mismatch`);
  }

  // Apples-to-apples deterministic 10-run steady-state benchmark (identical seed + 10 fixed RNGs
  // => identical rejection-sampling attempt count across portable and wasm-simd128 builds!).
  const benchMsg = enc.encode("deterministic-pq-jwt-apples-to-apples-benchmark");
  let detSignMs = 0;
  let detVerifyMs = 0;
  let detEvalMs = 0;
  const DET_RUNS = 10;
  for (let i = 0; i < DET_RUNS; i++) {
    const rnd = new Uint8Array(32).fill(i + 10);
    const tS0 = performance.now();
    let sig;
    try {
      sig = withWasmBuf(benchMsg, (mp, ml) =>
        withWasmBuf(
          rnd,
          (rp) =>
            withWasmBuf(wasm.max_sig_len(), (sp, sc) => {
              const n = wasm.sign(sk, mp, ml, rp, sp, sc);
              assert(n >= 853 && n <= sc, `det bench sign failed (${n})`);
              return memView().slice(sp, sp + n);
            }),
          { scrubHost: true }
        )
      );
    } finally {
      rnd.fill(0);
    }
    detSignMs += performance.now() - tS0;

    const tV0 = performance.now();
    withWasmBuf(benchMsg, (mp, ml) =>
      withWasmBuf(sig, (sp, sl) =>
        withWasmBuf(32, (op) => {
          assert(wasm.verify(vk, mp, ml, sp, sl, op) === 0, "det bench verify failed");
        })
      )
    );
    detVerifyMs += performance.now() - tV0;

    const tE0 = performance.now();
    withWasmBuf(benchMsg, (mp, ml) =>
      withWasmBuf(32, (op) => {
        assert(wasm.evaluate(sk, mp, ml, op) === 32, "det bench evaluate failed");
      })
    );
    detEvalMs += performance.now() - tE0;
  }

  assert(wasm.free_sk(sk) === 0, "vector free_sk failed");
  sk = 0;
  assert(wasm.free_vk(vk) === 0, "vector free_vk failed");
  vk = 0;
  console.log(
    `Parity Probe C (3/3 pinned v2 vectors bit-exact + deterministic ${DET_RUNS}-run bench): PASS`
  );
  console.log(
    `  Deterministic bench (${DET_RUNS} fixed RNGs): sign=${(detSignMs / DET_RUNS).toFixed(
      2
    )} ms, verify=${(detVerifyMs / DET_RUNS).toFixed(2)} ms, eval=${(
      detEvalMs / DET_RUNS
    ).toFixed(3)} ms`
  );
  } finally {
    vecSeed.fill(0);
    if (sk) wasm.free_sk(sk);
    if (vk) wasm.free_vk(vk);
  }
}

// =========================================================================
// Main Suite: 10 randomized PQ-JWTs + negative tests + latencies
// =========================================================================
const { wasm, memView, withWasmBuf } = await instantiate();

const pkByteLen = wasm.pk_byte_len();
const maxSigLen = wasm.max_sig_len();
assert(pkByteLen === 323328, `expected pk_byte_len=323328, got ${pkByteLen}`);
assert(maxSigLen === 951, `expected max_sig_len=951, got ${maxSigLen}`);

// 1. Keygen (Protocol v2) from OS CSPRNG 32-byte seed (scrubbing host JS seed right after copy).
const issuerSeed = new Uint8Array(32);
cryptoObj.getRandomValues(issuerSeed);
const issuerSeedCheck = issuerSeed.slice();

let skHandle = 0;
let vkHandle = 0;
let otherSk = 0;
let otherVk = 0;
try {
const tKg0 = performance.now();
skHandle = withWasmBuf(issuerSeed, (seedPtr) => wasm.keygen(seedPtr), { scrubHost: true });
const kgMs = performance.now() - tKg0;
assert(skHandle >= 1, `keygen failed (handle=${skHandle})`);
assert(issuerSeed.every((b) => b === 0), "host issuerSeed must be scrubbed after copy");

const seedHitsBeforeFree = countOccurrences(memView(), issuerSeedCheck);
assert(
  seedHitsBeforeFree === 1,
  `expected exactly 1 occurrence of issuerSeed in WASM SecretKey memory before free_sk, found ${seedHitsBeforeFree}`
);

// 2. Export public key & key_id, parse/cache VerifyingKey in WASM.
const pkWire = withWasmBuf(pkByteLen, (pkPtr) => {
  const written = wasm.pk_bytes(skHandle, pkPtr, pkByteLen);
  assert(written === pkByteLen, `pk_bytes returned ${written}`);
  return memView().slice(pkPtr, pkPtr + pkByteLen);
});
const skKeyId = withWasmBuf(32, (kidPtr) => {
  assert(wasm.key_id(skHandle, kidPtr) === 32, "key_id failed");
  return memView().slice(kidPtr, kidPtr + 32);
});

const tParse0 = performance.now();
vkHandle = withWasmBuf(pkWire, (pkPtr, len) => wasm.vk_from_bytes(pkPtr, len));
const parseMs = performance.now() - tParse0;
assert(vkHandle >= 1, `vk_from_bytes failed (handle=${vkHandle})`);

const vkKeyId = withWasmBuf(32, (kidPtr) => {
  assert(wasm.vk_key_id(vkHandle, kidPtr) === 32, "vk_key_id failed");
  return memView().slice(kidPtr, kidPtr + 32);
});
assert(bytesEqual(skKeyId, vkKeyId), "sk key_id must equal parsed vk key_id");

// Steady-state second keygen (after shared matrices A_1..A_6 are cached in LazyLock).
const otherSeed = new Uint8Array(32);
cryptoObj.getRandomValues(otherSeed);
const tKgWarm0 = performance.now();
otherSk = withWasmBuf(otherSeed, (p) => wasm.keygen(p), { scrubHost: true });
const kgWarmMs = performance.now() - tKgWarm0;
assert(otherSk > skHandle, "second keygen handle must be strictly monotonic");
assert(otherSeed.every((b) => b === 0), "host otherSeed must be scrubbed after copy");
const otherPkWire = withWasmBuf(pkByteLen, (p) => {
  assert(wasm.pk_bytes(otherSk, p, pkByteLen) === pkByteLen, "other pk_bytes failed");
  return memView().slice(p, p + pkByteLen);
});
otherVk = withWasmBuf(otherPkWire, (p, l) => wasm.vk_from_bytes(p, l));
assert(otherVk > vkHandle, "second vk handle must be strictly monotonic");
assert(wasm.free_sk(otherSk) === 0, "free_sk(otherSk) failed");
otherSk = 0;

// 3. Sign & verify 10 randomized PQ-JWTs (matching examples/pq_jwt.rs structure).
const kid = b64urlEncode(vkKeyId);
const vkCache = new Map([[kid, vkHandle]]);
const headerJson = `{"alg":"LATSIG-V2","typ":"JWT","kid":"${kid}"}`;
const payloadJson =
  '{"sub":"svc-inference-01","iss":"auth.internal","aud":"api-gateway","iat":1798000000,"exp":1798003600,"scope":"models:invoke tokens:verify"}';

const headerB64 = b64urlEncode(enc.encode(headerJson));
const payloadB64 = b64urlEncode(enc.encode(payloadJson));
const signingInput = `${headerB64}.${payloadB64}`;
const signingInputBytes = enc.encode(signingInput);

const tEval0 = performance.now();
const expectedVrfOut = withWasmBuf(signingInputBytes, (msgPtr, msgLen) =>
  withWasmBuf(32, (outPtr) => {
    assert(wasm.evaluate(skHandle, msgPtr, msgLen, outPtr) === 32, "evaluate failed");
    return memView().slice(outPtr, outPtr + 32);
  })
);
const evalMs = performance.now() - tEval0;

const RUNS = 10;
let signMsTotal = 0;
let verifyMsTotal = 0;
let sigLenTotal = 0;
let jwtLenTotal = 0;
let lastSigBytes = null;
let lastJwt = "";
const seenSigs = new Set();

for (let i = 0; i < RUNS; i++) {
  const rng = new Uint8Array(32);
  cryptoObj.getRandomValues(rng);

  const tS0 = performance.now();
  let sigBytes;
  try {
    sigBytes = withWasmBuf(signingInputBytes, (msgPtr, msgLen) =>
      withWasmBuf(
        rng,
        (rngPtr) =>
          withWasmBuf(maxSigLen, (sigPtr, sigCap) => {
            const slen = wasm.sign(skHandle, msgPtr, msgLen, rngPtr, sigPtr, sigCap);
            assert(slen >= 853 && slen <= maxSigLen, `unexpected sig len ${slen}`);
            assert(wasm.last_sig_len() === slen, "last_sig_len mismatch");
            return memView().slice(sigPtr, sigPtr + slen);
          }),
        { scrubHost: true }
      )
    );
  } finally {
    rng.fill(0);
  }
  signMsTotal += performance.now() - tS0;
  assert(rng.every((b) => b === 0), `host rng[${i}] must be scrubbed after copy`);

  const sigB64 = b64urlEncode(sigBytes);
  seenSigs.add(sigB64);
  const jwt = `${signingInput}.${sigB64}`;
  sigLenTotal += sigBytes.length;
  jwtLenTotal += jwt.length;

  const parts = jwt.split(".");
  assert(parts.length === 3, "JWT must have 3 dot-separated parts");
  const parsedHeader = JSON.parse(dec.decode(b64urlDecodeStrict(parts[0])));
  const cachedVk = vkCache.get(parsedHeader.kid);
  assert(cachedVk !== undefined, "unknown kid");
  const decodedSig = b64urlDecodeStrict(parts[2]);
  const verifyMsgBytes = enc.encode(`${parts[0]}.${parts[1]}`);

  const tV0 = performance.now();
  const vrfOut = withWasmBuf(verifyMsgBytes, (msgPtr, msgLen) =>
    withWasmBuf(decodedSig, (sigPtr, sigLen) =>
      withWasmBuf(32, (outPtr) => {
        const rc = wasm.verify(cachedVk, msgPtr, msgLen, sigPtr, sigLen, outPtr);
        assert(rc === 0, `verify failed on valid JWT #${i} (rc=${rc})`);
        return memView().slice(outPtr, outPtr + 32);
      })
    )
  );
  verifyMsTotal += performance.now() - tV0;

  assert(bytesEqual(vrfOut, expectedVrfOut), `VRF output mismatch on JWT #${i}`);
  lastSigBytes = sigBytes;
  lastJwt = jwt;
}

assert(seenSigs.size === RUNS, "randomized signatures must be distinct across fresh RNG draws");

// 4. Negative checks: tampered payload, flipped sig bit, wrong key, non-canonical base64url,
//    and oversized FFI length guards (0xFFFFFFFF).
function verifyInWasm(vkH, msgBytes, sigBytes) {
  return withWasmBuf(msgBytes, (mPtr, mLen) =>
    withWasmBuf(sigBytes, (sPtr, sLen) =>
      withWasmBuf(32, (oPtr) => wasm.verify(vkH, mPtr, mLen, sPtr, sLen, oPtr))
    )
  );
}

const tamperedPayload = payloadJson.replace("models:invoke", "admin:superuser");
assert(tamperedPayload !== payloadJson, "payload replacement failed");
const tamperedInput = enc.encode(`${headerB64}.${b64urlEncode(enc.encode(tamperedPayload))}`);
assert(verifyInWasm(vkHandle, tamperedInput, lastSigBytes) < 0, "tampered payload must fail");

const flippedSig = lastSigBytes.slice();
flippedSig[42] ^= 0x01;
assert(verifyInWasm(vkHandle, signingInputBytes, flippedSig) < 0, "flipped sig bit must fail");

assert(verifyInWasm(otherVk, signingInputBytes, lastSigBytes) < 0, "wrong verifying key must fail");

// Oversized FFI length guard check (must return error cleanly without UB/trap).
assert(wasm.vk_from_bytes(16, 0xffffffff) === 0, "vk_from_bytes(ptr, 0xFFFFFFFF) must return 0");
assert(
  wasm.verify(vkHandle, 16, 0xffffffff, 16, 886, 0) < 0,
  "verify with msg_len=0xFFFFFFFF must fail cleanly"
);
assert(
  wasm.verify(vkHandle, 16, 4, 16, 0xffffffff, 0) < 0,
  "verify with sig_len=0xFFFFFFFF must fail cleanly"
);

for (const bad of ["A", "AAAAA"]) {
  let threw = false;
  try {
    b64urlDecodeStrict(bad);
  } catch {
    threw = true;
  }
  assert(threw, `invalid base64url "${bad}" must be rejected`);
}
const base3 = Math.floor((lastSigBytes.length - 2) / 3) * 3;
for (const sample of [
  lastSigBytes.subarray(0, 1),
  lastSigBytes.subarray(0, 2),
  lastSigBytes.subarray(0, base3 + 1),
  lastSigBytes.subarray(0, base3 + 2),
]) {
  const canonical = b64urlEncode(sample);
  assert(bytesEqual(b64urlDecodeStrict(canonical), sample), "canonical decode mismatch");
  const lastChar = canonical[canonical.length - 1];
  const idx = B64URL.indexOf(lastChar);
  const malleable = canonical.slice(0, -1) + B64URL[idx ^ 1];
  let threw = false;
  try {
    b64urlDecodeStrict(malleable);
  } catch {
    threw = true;
  }
  assert(threw, "non-canonical base64url trailing pad bits must be rejected");
}

// 5. Free secret key handle and verify SecretKey::drop + scrub_stack zeroized WASM linear memory!
const freedSk = skHandle;
assert(wasm.free_sk(freedSk) === 0, "free_sk(skHandle) failed");
skHandle = 0;
assert(wasm.free_sk(freedSk) === -2, "double free_sk must return ERR_INVALID_HANDLE (-2)");
const seedHitsAfterFree = countOccurrences(memView(), issuerSeedCheck);
issuerSeedCheck.fill(0);
assert(
  seedHitsAfterFree === 0,
  `expected 0 occurrences of issuerSeed in WASM linear memory after free_sk, found ${seedHitsAfterFree}`
);
assert(wasm.free_vk(vkHandle) === 0, "free_vk(vkHandle) failed");
vkHandle = 0;
assert(wasm.free_vk(otherVk) === 0, "free_vk(otherVk) failed");
otherVk = 0;

console.log(
  `Verified ${RUNS}/${RUNS} randomized PQ-JWTs + rejected tampered payload, flipped sig bit, wrong key, oversized FFI lengths & non-canonical base64url.`
);
console.log(
  `Secret-key zeroization in WASM linear memory: seed occurrences before free_sk = ${seedHitsBeforeFree}, after free_sk = ${seedHitsAfterFree} (PASS)`
);
console.log(`  key_id (pk_hash[..32])       : ${hex(vkKeyId)}`);
console.log(`  Unique deterministic VRF jti : ${hex(expectedVrfOut)}`);
console.log(`  First keygen (+ A_1..A_6)    : ${kgMs.toFixed(2)} ms`);
console.log(`  Warm keygen (steady-state)   : ${kgWarmMs.toFixed(2)} ms`);
console.log(`  VerifyingKey parse (323 kB)  : ${parseMs.toFixed(2)} ms`);
console.log(`  Evaluate (constant-time)     : ${evalMs.toFixed(2)} ms`);
console.log(`  Mean sign   (${RUNS} runs)        : ${(signMsTotal / RUNS).toFixed(2)} ms`);
console.log(`  Mean verify (${RUNS} runs)        : ${(verifyMsTotal / RUNS).toFixed(2)} ms`);
console.log(
  `  Mean raw sig / full JWT size : ${(sigLenTotal / RUNS).toFixed(1)} B / ${(
    jwtLenTotal / RUNS
  ).toFixed(1)} B (last JWT = ${lastJwt.length} B, sig = ${lastSigBytes.length} B)`
);
} finally {
  issuerSeed.fill(0);
  issuerSeedCheck.fill(0);
  if (skHandle) wasm.free_sk(skHandle);
  if (vkHandle) wasm.free_vk(vkHandle);
  if (otherSk) wasm.free_sk(otherSk);
  if (otherVk) wasm.free_vk(otherVk);
}
