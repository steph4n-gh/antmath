// Zero-dependency Live HTTP API Gateway PQ-JWT Cookie-Auth Integration Test.
//
// Runs an ephemeral localhost (`127.0.0.1:0`) Issuer + API Gateway HTTP server backed by the
// compiled WebAssembly SIMD128 `lattice-sig` module (`wasm-simd128` by default), proving:
//   1. Real ~1.48 KB PQ-JWT auth cookies (`Set-Cookie: session=<jwt>; HttpOnly; Secure;
//      SameSite=Strict; Path=/`) fit comfortably under the 4,096-byte RFC 6265 browser cookie
//      limit with > 2.5 KB headroom.
//   2. Authenticated `GET /api/protected` verifies against a multi-key cached JWKS store and
//      returns the unique deterministic 32-byte VRF `jti` (identical across randomized tokens
//      over the same signing input).
//   3. Zero-downtime issuer key rotation (Key 1 -> Key 2): both Key 1 & Key 2 tokens succeed
//      while both are active; after Key 1 revocation & WASM secret wipe, Key 2 succeeds (200)
//      and Key 1 fails (401).
//   4. Adversarial rejection suite:
//      - HTTP 400 on malformed JSON, `null`, and array login bodies
//      - HTTP 401 on expired (`exp <= now`), fractional `exp`, future `nbf`, non-numeric `nbf`,
//        wrong `aud`, wrong `iss`, `"crit"` header extension, invalid UTF-8 payload, duplicate
//        top-level & nested JSON keys, lone UTF-16 surrogate, tampered payload, flipped signature
//        bit, non-canonical base64url trailing pad bits, and missing cookie.
//   5. Clean shutdown + verified 0-residue scrubbing of ALL issuer seeds in WASM linear memory
//      and host JS buffers (including exception-safe `finally` scrubbing).
//
// Usage:
//   node crates/lattice-sig-wasm/demo_http_cookie_auth.mjs [path/to/lattice_sig_wasm.wasm]
//   bun  crates/lattice-sig-wasm/demo_http_cookie_auth.mjs [path/to/lattice_sig_wasm.wasm]

import http from "node:http";
import { readFileSync } from "node:fs";
import { webcrypto } from "node:crypto";
import { fileURLToPath } from "node:url";
import { dirname, resolve } from "node:path";

const cryptoObj = globalThis.crypto ?? webcrypto;
const __dirname = dirname(fileURLToPath(import.meta.url));
const wasmPath =
  process.argv[2] ??
  resolve(
    __dirname,
    "../../target/wasm-simd128/wasm32-unknown-unknown/release/lattice_sig_wasm.wasm"
  );

const B64URL = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const B64REV = new Int16Array(128).fill(-1);
for (let i = 0; i < B64URL.length; i++) {
  B64REV[B64URL.charCodeAt(i)] = i;
}

const MAX_JSON_DEPTH = 16;
const enc = new TextEncoder();
const dec = new TextDecoder("utf-8", { fatal: true });

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function hex(bytes) {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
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

// Strict RFC 4648 §3.5 canonical base64url decoder.
function b64urlDecodeStrict(str) {
  if (str.length % 4 === 1) {
    throw new Error("invalid_base64url_length");
  }
  const out = new Uint8Array(Math.floor((str.length * 3) / 4));
  let outPos = 0;
  let buf = 0;
  let bits = 0;
  for (let i = 0; i < str.length; i++) {
    const code = str.charCodeAt(i);
    const val = code < 128 ? B64REV[code] : -1;
    if (val < 0) {
      throw new Error("invalid_base64url_char");
    }
    buf = (buf << 6) | val;
    bits += 6;
    if (bits >= 8) {
      bits -= 8;
      out[outPos++] = (buf >> bits) & 0xff;
    }
  }
  if (bits > 0 && (buf & ((1 << bits) - 1)) !== 0) {
    throw new Error("non_canonical_base64url_pad_bits");
  }
  return out.subarray(0, outPos);
}

// Strict recursive RFC 8259 JSON object parser (matching `lattice_sig::jwt`):
// - Top-level value MUST be a JSON object `{ ... }` with zero trailing bytes.
// - Enforces container nesting depth <= 16.
// - Rejects duplicate keys at EVERY object nesting level (checked after string escape decoding).
// - Rejects unescaped control chars (0x00..0x1F), lone UTF-16 surrogates, leading-zero numbers,
//   and malformed syntax.
const U64_MAX_BIGINT = 0xffffffffffffffffn;
const PURE_UINT_RE = /^(0|[1-9][0-9]*)$/;

function parseStrictJsonObjectWithUintMeta(text) {
  let pos = 0;
  const len = text.length;
  const topUintMeta = new Map(); // top-level key -> exact BigInt if raw JSON token is pure uint <= u64::MAX
  let lastRawToken = null;

  function skipWs() {
    while (pos < len) {
      const c = text.charCodeAt(pos);
      if (c === 0x20 || c === 0x09 || c === 0x0a || c === 0x0d) {
        pos++;
      } else {
        break;
      }
    }
  }

  function parseHex4() {
    if (pos + 4 > len) throw new Error("truncated_unicode_escape");
    let v = 0;
    for (let k = 0; k < 4; k++) {
      const c = text.charCodeAt(pos++);
      if (c >= 0x30 && c <= 0x39) v = (v << 4) | (c - 0x30);
      else if (c >= 0x61 && c <= 0x66) v = (v << 4) | (c - 0x61 + 10);
      else if (c >= 0x41 && c <= 0x46) v = (v << 4) | (c - 0x41 + 10);
      else throw new Error("invalid_unicode_escape");
    }
    return v;
  }

  function parseString() {
    if (text.charCodeAt(pos) !== 0x22) throw new Error("expected_quote");
    pos++;
    let out = "";
    while (pos < len) {
      const c = text.charCodeAt(pos);
      if (c === 0x22) {
        pos++;
        return out;
      }
      if (c === 0x5c) {
        pos++;
        if (pos >= len) throw new Error("unterminated_escape");
        const esc = text.charCodeAt(pos++);
        switch (esc) {
          case 0x22:
            out += '"';
            break;
          case 0x5c:
            out += "\\";
            break;
          case 0x2f:
            out += "/";
            break;
          case 0x62:
            out += "\b";
            break;
          case 0x66:
            out += "\f";
            break;
          case 0x6e:
            out += "\n";
            break;
          case 0x72:
            out += "\r";
            break;
          case 0x74:
            out += "\t";
            break;
          case 0x75: {
            const hi = parseHex4();
            if (hi >= 0xd800 && hi <= 0xdbff) {
              if (text.slice(pos, pos + 2) !== "\\u") {
                throw new Error("lone_high_surrogate");
              }
              pos += 2;
              const lo = parseHex4();
              if (lo < 0xdc00 || lo > 0xdfff) {
                throw new Error("invalid_low_surrogate");
              }
              out += String.fromCodePoint(0x10000 + (((hi - 0xd800) << 10) | (lo - 0xdc00)));
            } else if (hi >= 0xdc00 && hi <= 0xdfff) {
              throw new Error("lone_low_surrogate");
            } else {
              out += String.fromCharCode(hi);
            }
            break;
          }
          default:
            throw new Error("invalid_escape");
        }
      } else if (c < 0x20) {
        throw new Error("unescaped_control_char");
      } else if (c >= 0xd800 && c <= 0xdbff) {
        const next = pos + 1 < len ? text.charCodeAt(pos + 1) : 0;
        if (next < 0xdc00 || next > 0xdfff) throw new Error("lone_high_surrogate");
        out += text.slice(pos, pos + 2);
        pos += 2;
      } else if (c >= 0xdc00 && c <= 0xdfff) {
        throw new Error("lone_low_surrogate");
      } else {
        out += text[pos++];
      }
    }
    throw new Error("unterminated_string");
  }

  function parseNumber() {
    const start = pos;
    if (text.charCodeAt(pos) === 0x2d) pos++;
    if (pos >= len) throw new Error("invalid_number");
    const first = text.charCodeAt(pos);
    if (first === 0x30) {
      pos++;
      if (pos < len && text.charCodeAt(pos) >= 0x30 && text.charCodeAt(pos) <= 0x39) {
        throw new Error("leading_zero_number");
      }
    } else if (first >= 0x31 && first <= 0x39) {
      pos++;
      while (pos < len && text.charCodeAt(pos) >= 0x30 && text.charCodeAt(pos) <= 0x39) pos++;
    } else {
      throw new Error("invalid_number");
    }
    if (pos < len && text.charCodeAt(pos) === 0x2e) {
      pos++;
      if (pos >= len || text.charCodeAt(pos) < 0x30 || text.charCodeAt(pos) > 0x39) {
        throw new Error("missing_fraction_digits");
      }
      while (pos < len && text.charCodeAt(pos) >= 0x30 && text.charCodeAt(pos) <= 0x39) pos++;
    }
    if (pos < len && (text.charCodeAt(pos) === 0x65 || text.charCodeAt(pos) === 0x45)) {
      pos++;
      if (pos < len && (text.charCodeAt(pos) === 0x2b || text.charCodeAt(pos) === 0x2d)) pos++;
      if (pos >= len || text.charCodeAt(pos) < 0x30 || text.charCodeAt(pos) > 0x39) {
        throw new Error("missing_exponent_digits");
      }
      while (pos < len && text.charCodeAt(pos) >= 0x30 && text.charCodeAt(pos) <= 0x39) pos++;
    }
    const raw = text.slice(start, pos);
    lastRawToken = raw;
    const num = Number(raw);
    if (!Number.isFinite(num)) throw new Error("non_finite_number");
    return num;
  }

  function parseValue(depth) {
    skipWs();
    if (pos >= len) throw new Error("unexpected_eof");
    const c = text.charCodeAt(pos);
    if (c === 0x22) return parseString();
    if (c === 0x7b) return parseObject(depth + 1);
    if (c === 0x5b) return parseArray(depth + 1);
    if (c === 0x2d || (c >= 0x30 && c <= 0x39)) return parseNumber();
    if (text.startsWith("true", pos)) {
      pos += 4;
      return true;
    }
    if (text.startsWith("false", pos)) {
      pos += 5;
      return false;
    }
    if (text.startsWith("null", pos)) {
      pos += 4;
      return null;
    }
    throw new Error("unexpected_token");
  }

  function parseArray(depth) {
    if (depth > MAX_JSON_DEPTH) throw new Error("json_depth_exceeded");
    pos++; // '['
    const arr = [];
    skipWs();
    if (pos < len && text.charCodeAt(pos) === 0x5d) {
      pos++;
      return arr;
    }
    while (true) {
      arr.push(parseValue(depth));
      skipWs();
      if (pos >= len) throw new Error("unterminated_array");
      const c = text.charCodeAt(pos);
      if (c === 0x2c) {
        pos++;
      } else if (c === 0x5d) {
        pos++;
        return arr;
      } else {
        throw new Error("expected_comma_or_rbracket");
      }
    }
  }

  function parseObject(depth) {
    if (depth > MAX_JSON_DEPTH) throw new Error("json_depth_exceeded");
    if (text.charCodeAt(pos) !== 0x7b) throw new Error("expected_object");
    pos++; // '{'
    const obj = Object.create(null);
    const seen = new Set();
    skipWs();
    if (pos < len && text.charCodeAt(pos) === 0x7d) {
      pos++;
      return obj;
    }
    while (true) {
      skipWs();
      const key = parseString();
      if (seen.has(key)) {
        throw new Error(`duplicate_json_key:${key}`);
      }
      seen.add(key);
      skipWs();
      if (pos >= len || text.charCodeAt(pos) !== 0x3a) throw new Error("expected_colon");
      pos++;
      lastRawToken = null;
      const val = parseValue(depth);
      obj[key] = val;
      if (depth === 1 && typeof val === "number" && lastRawToken !== null && PURE_UINT_RE.test(lastRawToken)) {
        const bi = BigInt(lastRawToken);
        if (bi <= U64_MAX_BIGINT) {
          topUintMeta.set(key, bi);
        }
      }
      skipWs();
      if (pos >= len) throw new Error("unterminated_object");
      const c = text.charCodeAt(pos);
      if (c === 0x2c) {
        pos++;
      } else if (c === 0x7d) {
        pos++;
        return obj;
      } else {
        throw new Error("expected_comma_or_rbrace");
      }
    }
  }

  skipWs();
  if (pos >= len || text.charCodeAt(pos) !== 0x7b) {
    throw new Error("json_not_object");
  }
  const result = parseObject(1);
  skipWs();
  if (pos !== len) {
    throw new Error("trailing_bytes");
  }
  return { obj: result, topUintMeta };
}

function parseStrictJsonObject(text) {
  return parseStrictJsonObjectWithUintMeta(text).obj;
}

function countOccurrences(haystack, needle) {
  let count = 0;
  outer: for (let i = 0; i <= haystack.length - needle.length; i++) {
    if (haystack[i] !== needle[0]) continue;
    for (let j = 1; j < needle.length; j++) {
      if (haystack[i + j] !== needle[j]) continue outer;
    }
    count++;
  }
  return count;
}

function httpRequest({ port, method, path, headers = {}, body = null }) {
  return new Promise((resolveReq, rejectReq) => {
    const req = http.request(
      { hostname: "127.0.0.1", port, method, path, headers },
      (res) => {
        const chunks = [];
        res.on("data", (c) => chunks.push(c));
        res.on("end", () => {
          const text = Buffer.concat(chunks).toString("utf8");
          resolveReq({
            status: res.statusCode,
            headers: res.headers,
            text,
            json: text.length > 0 ? JSON.parse(text) : null,
          });
        });
      }
    );
    req.on("error", rejectReq);
    if (body !== null) {
      req.write(body);
    }
    req.end();
  });
}

function extractSessionCookie(setCookieHeader) {
  const raw = Array.isArray(setCookieHeader) ? setCookieHeader[0] : setCookieHeader;
  assert(typeof raw === "string" && raw.startsWith("session="), "missing Set-Cookie: session=...");
  const token = raw.slice("session=".length).split(";")[0];
  return { raw, token };
}

function parseCookieHeader(cookieHeader) {
  if (!cookieHeader) return null;
  for (const part of cookieHeader.split(";")) {
    const trimmed = part.trim();
    if (trimmed.startsWith("session=")) {
      return trimmed.slice("session=".length);
    }
  }
  return null;
}

const runtimeName =
  typeof Bun !== "undefined" ? `Bun ${Bun.version}` : `Node.js ${process.version}`;
const wasmBytes = readFileSync(wasmPath);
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

const backend = withWasmBuf(64, (ptr, cap) => {
  const n = wasm.backend_name(ptr, cap);
  assert(n > 0 && n <= cap, `backend_name failed (${n})`);
  return dec.decode(memView().subarray(ptr, ptr + n));
});

const PK_LEN = wasm.pk_byte_len();
const MAX_SIG_LEN = wasm.max_sig_len();
const EXPECTED_ISS = "auth.internal";
const EXPECTED_AUD = "api-gateway";

// Multi-issuer cached JWKS store (`kid -> vkHandle`) + active signing key in WASM.
const jwksCache = new Map();
let activeIssuer = null; // { skHandle, kid }
const serverNowSec = () => 1_798_000_120;

function createIssuerKeypair() {
  const seed = new Uint8Array(32);
  cryptoObj.getRandomValues(seed);
  const seedScanCopy = seed.slice(); // scrubbed at shutdown or on construction error
  let skHandle = 0;
  let vkHandle = 0;
  try {
    skHandle = withWasmBuf(seed, (p) => wasm.keygen(p), { scrubHost: true });
    assert(skHandle >= 1, `keygen failed (${skHandle})`);
    assert(seed.every((b) => b === 0), "host seed must be scrubbed immediately");

    const pkWire = withWasmBuf(PK_LEN, (p, cap) => {
      assert(wasm.pk_bytes(skHandle, p, cap) === cap, "pk_bytes failed");
      return memView().slice(p, p + cap);
    });
    vkHandle = withWasmBuf(pkWire, (p, l) => wasm.vk_from_bytes(p, l));
    assert(vkHandle >= 1, `vk_from_bytes failed (${vkHandle})`);

    const keyId = withWasmBuf(32, (p) => {
      assert(wasm.vk_key_id(vkHandle, p) === 32, "vk_key_id failed");
      return memView().slice(p, p + 32);
    });
    const kid = b64urlEncode(keyId);
    assert(kid.length === 43, `expected 43-char kid, got ${kid.length}`);
    jwksCache.set(kid, vkHandle);
    return { skHandle, vkHandle, kid, seedScanCopy };
  } catch (err) {
    if (vkHandle) wasm.free_vk(vkHandle);
    if (skHandle) wasm.free_sk(skHandle);
    seedScanCopy.fill(0);
    throw err;
  } finally {
    seed.fill(0);
  }
}

function signRawJwtInWasm(skHandle, headerBytes, payloadBytes) {
  const signingInput = `${b64urlEncode(headerBytes)}.${b64urlEncode(payloadBytes)}`;
  const signingInputBytes = enc.encode(signingInput);
  const rng = new Uint8Array(32);
  cryptoObj.getRandomValues(rng);

  const t0 = performance.now();
  let sigBytes;
  try {
    sigBytes = withWasmBuf(signingInputBytes, (mp, ml) =>
      withWasmBuf(
        rng,
        (rp) =>
          withWasmBuf(MAX_SIG_LEN, (sp, sc) => {
            const n = wasm.sign(skHandle, mp, ml, rp, sp, sc);
            assert(n >= 853 && n <= sc, `sign failed (${n})`);
            return memView().slice(sp, sp + n);
          }),
        { scrubHost: true }
      )
    );
  } finally {
    rng.fill(0);
  }
  const signMs = performance.now() - t0;
  assert(rng.every((b) => b === 0), "host signing rng must be scrubbed immediately");

  const token = `${signingInput}.${b64urlEncode(sigBytes)}`;
  return { token, sigBytes, signingInputBytes, signMs };
}

function signJwtInWasm(skHandle, kid, claimsObj) {
  const headerJson = JSON.stringify({ alg: "LATSIG-V2", typ: "JWT", kid });
  const payloadJson = JSON.stringify(claimsObj);
  return signRawJwtInWasm(skHandle, enc.encode(headerJson), enc.encode(payloadJson));
}

function verifyJwtCookieInWasm(token, nowSec) {
  const parts = token.split(".");
  if (parts.length !== 3 || !parts[0] || !parts[1] || !parts[2]) {
    return { ok: false, error: "malformed_token" };
  }
  let headerBytes, payloadBytes, sigBytes;
  try {
    headerBytes = b64urlDecodeStrict(parts[0]);
    payloadBytes = b64urlDecodeStrict(parts[1]);
    sigBytes = b64urlDecodeStrict(parts[2]);
  } catch (e) {
    return { ok: false, error: `invalid_base64url:${e.message}` };
  }

  let headerText;
  try {
    headerText = dec.decode(headerBytes);
  } catch {
    return { ok: false, error: "invalid_utf8" };
  }
  let header;
  try {
    header = parseStrictJsonObject(headerText);
  } catch (e) {
    return { ok: false, error: `malformed_header:${e.message}` };
  }
  if ("crit" in header) return { ok: false, error: "unsupported_crit" };
  if (header.alg !== "LATSIG-V2") return { ok: false, error: "unsupported_alg" };
  if (header.typ !== "JWT") return { ok: false, error: "unsupported_typ" };
  if (typeof header.kid !== "string" || header.kid.length !== 43) {
    return { ok: false, error: "invalid_kid" };
  }
  const vkHandle = jwksCache.get(header.kid);
  if (vkHandle === undefined) {
    return { ok: false, error: "unknown_kid" };
  }

  // Cryptographic verification BEFORE parsing or trusting payload claims.
  const verifyMsgBytes = enc.encode(`${parts[0]}.${parts[1]}`);
  const t0 = performance.now();
  const verifyRes = withWasmBuf(verifyMsgBytes, (mp, ml) =>
    withWasmBuf(sigBytes, (sp, sl) =>
      withWasmBuf(32, (op) => {
        const rc = wasm.verify(vkHandle, mp, ml, sp, sl, op);
        return { rc, vrfOut: rc === 0 ? memView().slice(op, op + 32) : null };
      })
    )
  );
  const verifyMs = performance.now() - t0;
  if (verifyRes.rc !== 0) {
    return { ok: false, error: "invalid_signature" };
  }

  let payloadText;
  try {
    payloadText = dec.decode(payloadBytes);
  } catch {
    return { ok: false, error: "invalid_utf8" };
  }
  let claims;
  let topUintMeta;
  try {
    const parsed = parseStrictJsonObjectWithUintMeta(payloadText);
    claims = parsed.obj;
    topUintMeta = parsed.topUintMeta;
  } catch (e) {
    return { ok: false, error: `malformed_payload:${e.message}` };
  }
  const nowBig = BigInt(nowSec);
  if (!topUintMeta.has("exp")) {
    return { ok: false, error: "invalid_exp" };
  }
  if (nowBig >= topUintMeta.get("exp")) {
    return { ok: false, error: "token_expired" };
  }
  if ("nbf" in claims) {
    if (!topUintMeta.has("nbf")) {
      return { ok: false, error: "invalid_nbf" };
    }
    if (topUintMeta.get("nbf") > nowBig) {
      return { ok: false, error: "token_not_yet_valid" };
    }
  }
  if ("iat" in claims && !topUintMeta.has("iat")) {
    return { ok: false, error: "invalid_iat" };
  }
  if ("sub" in claims && typeof claims.sub !== "string") {
    return { ok: false, error: "invalid_sub" };
  }
  if (typeof claims.iss !== "string" || claims.iss !== EXPECTED_ISS) {
    return { ok: false, error: "issuer_mismatch" };
  }
  if (typeof claims.aud !== "string" || claims.aud !== EXPECTED_AUD) {
    return { ok: false, error: "audience_mismatch" };
  }

  // Preserve exact u64 integer precision (no IEEE-754 rounding for values > 2^53 - 1, e.g. u64::MAX).
  claims.exp = topUintMeta.get("exp");
  if (topUintMeta.has("nbf")) claims.nbf = topUintMeta.get("nbf");
  if (topUintMeta.has("iat")) claims.iat = topUintMeta.get("iat");

  return {
    ok: true,
    kid: header.kid,
    claims,
    vrfJti: hex(verifyRes.vrfOut),
    verifyMs,
  };
}

// Start ephemeral localhost HTTP server combining Issuer (`/auth/login`, `/jwks`) and
// API Gateway (`/api/protected`).
const server = http.createServer((req, res) => {
  const chunks = [];
  req.on("data", (c) => chunks.push(c));
  req.on("end", () => {
    const bodyBuf = Buffer.concat(chunks);

    if (req.method === "GET" && req.url === "/jwks") {
      res.writeHead(200, { "Content-Type": "application/json" });
      res.end(JSON.stringify({ kids: Array.from(jwksCache.keys()), backend }));
      return;
    }

    if (req.method === "POST" && req.url === "/auth/login") {
      let reqBody;
      try {
        const bodyText = dec.decode(bodyBuf);
        reqBody = parseStrictJsonObject(bodyText);
      } catch {
        res.writeHead(400, { "Content-Type": "application/json" });
        res.end(JSON.stringify({ error: "malformed_json" }));
        return;
      }
      const claims = {
        sub: "sub" in reqBody ? reqBody.sub : "svc-inference-01",
        iss: "iss" in reqBody ? reqBody.iss : EXPECTED_ISS,
        aud: "aud" in reqBody ? reqBody.aud : EXPECTED_AUD,
        iat: "iat" in reqBody ? reqBody.iat : 1_798_000_000,
        nbf: "nbf" in reqBody ? reqBody.nbf : 1_798_000_000,
        exp: "exp" in reqBody ? reqBody.exp : 1_798_003_600,
        scope: "scope" in reqBody ? reqBody.scope : "models:invoke tokens:verify",
      };
      const { token, sigBytes, signMs } = signJwtInWasm(
        activeIssuer.skHandle,
        activeIssuer.kid,
        claims
      );
      const cookieHeader = `session=${token}; HttpOnly; Secure; SameSite=Strict; Path=/`;
      res.writeHead(200, {
        "Content-Type": "application/json",
        "Set-Cookie": cookieHeader,
      });
      res.end(
        JSON.stringify({
          kid: activeIssuer.kid,
          sigBytes: sigBytes.length,
          jwtBytes: token.length,
          cookieHeaderBytes: enc.encode(cookieHeader).length,
          signMs: Number(signMs.toFixed(2)),
        })
      );
      return;
    }

    if (req.method === "GET" && req.url === "/api/protected") {
      const token = parseCookieHeader(req.headers.cookie);
      if (!token) {
        res.writeHead(401, { "Content-Type": "application/json" });
        res.end(JSON.stringify({ error: "missing_cookie" }));
        return;
      }
      const verdict = verifyJwtCookieInWasm(token, serverNowSec());
      if (!verdict.ok) {
        res.writeHead(401, { "Content-Type": "application/json" });
        res.end(JSON.stringify({ error: verdict.error }));
        return;
      }
      res.writeHead(200, { "Content-Type": "application/json" });
      res.end(
        JSON.stringify({
          ok: true,
          sub: verdict.claims.sub,
          kid: verdict.kid,
          vrfJti: verdict.vrfJti,
          verifyMs: Number(verdict.verifyMs.toFixed(2)),
          backend,
        })
      );
      return;
    }

    res.writeHead(404, { "Content-Type": "application/json" });
    res.end(JSON.stringify({ error: "not_found" }));
  });
});

let key1 = null;
let key2 = null;

try {
  await new Promise((r) => server.listen(0, "127.0.0.1", r));
  const { port } = server.address();

  console.log(
    `=== Live HTTP PQ-JWT Cookie-Auth Integration Test (${runtimeName}) ===`
  );
  console.log(
    `WASM binary : ${wasmPath} (${wasmBytes.length.toLocaleString()} B = ${(
      wasmBytes.length / 1024
    ).toFixed(1)} KiB)`
  );
  console.log(`Backend     : ${backend}`);
  console.log(`HTTP server : http://127.0.0.1:${port} (ephemeral localhost)\n`);

  // 1. Provision Issuer Key 1 and issue PQ-JWT session cookie.
  key1 = createIssuerKeypair();
  activeIssuer = key1;

  const login1 = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ sub: "svc-inference-01" }),
  });
  assert(login1.status === 200, `login1 failed: ${login1.status}`);
  const { raw: cookie1Raw, token: tok1 } = extractSessionCookie(
    login1.headers["set-cookie"]
  );
  assert(cookie1Raw.includes("HttpOnly"), "cookie missing HttpOnly");
  assert(cookie1Raw.includes("Secure"), "cookie missing Secure");
  assert(cookie1Raw.includes("SameSite=Strict"), "cookie missing SameSite=Strict");
  const cookieBytes = enc.encode(cookie1Raw).length;
  const headroom = 4096 - cookieBytes;
  assert(
    cookieBytes < 4096 && headroom > 2500,
    `cookie exceeded budget: ${cookieBytes} B (headroom ${headroom} B)`
  );

  // Verify Key 1 cookie via live HTTP GET /api/protected.
  const prot1 = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok1}` },
  });
  assert(prot1.status === 200 && prot1.json.ok === true, "prot1 should succeed (200)");
  assert(prot1.json.kid === key1.kid, "prot1 kid mismatch");

  // Issue second randomized token for identical claims -> distinct JWT, identical VRF jti!
  const login1b = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ sub: "svc-inference-01" }),
  });
  const { token: tok1b } = extractSessionCookie(login1b.headers["set-cookie"]);
  assert(tok1b !== tok1, "randomized PQ-JWTs must differ across fresh RNG draws");
  const prot1b = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok1b}` },
  });
  assert(prot1b.status === 200, "prot1b should succeed (200)");
  assert(
    prot1b.json.vrfJti === prot1.json.vrfJti,
    "deterministic VRF jti must match across randomized signatures"
  );

  console.log(
    `[PASS] Cookie budget & auth    : JWT=${login1.json.jwtBytes} B (sig=${login1.json.sigBytes} B), Set-Cookie=${cookieBytes} B (< 4096 B, ${headroom} B headroom), sign=${login1.json.signMs} ms, verify=${prot1.json.verifyMs} ms`
  );
  console.log(
    `[PASS] Deterministic VRF jti   : ${prot1.json.vrfJti} (identical across 2 distinct randomized tokens)`
  );

  // 2. Zero-downtime Key Rotation (Key 1 -> Key 2).
  key2 = createIssuerKeypair();
  activeIssuer = key2; // Switch issuer to Key 2 while Key 1 stays in cached JWKS.

  const jwksBoth = await httpRequest({ port, method: "GET", path: "/jwks" });
  assert(jwksBoth.status === 200 && jwksBoth.json.kids.length === 2, "expected 2 active JWKS keys");

  const login2 = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ sub: "svc-inference-01" }),
  });
  assert(login2.status === 200, "login2 failed");
  const { token: tok2 } = extractSessionCookie(login2.headers["set-cookie"]);

  const rotCheckOld = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok1}` },
  });
  const rotCheckNew = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok2}` },
  });
  assert(rotCheckOld.status === 200 && rotCheckNew.status === 200, "both keys must verify during overlap");
  assert(rotCheckNew.json.kid === key2.kid, "tok2 kid mismatch");
  assert(rotCheckNew.json.vrfJti !== rotCheckOld.json.vrfJti, "different keys must yield distinct VRF jti");

  // Revoke Key 1 from JWKS + wipe sk1 in WASM!
  jwksCache.delete(key1.kid);
  assert(wasm.free_vk(key1.vkHandle) === 0, "free_vk(key1) failed");
  assert(wasm.free_sk(key1.skHandle) === 0, "free_sk(key1) failed");
  key1.vkHandle = 0;
  key1.skHandle = 0;

  const afterRevokeNew = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok2}` },
  });
  const afterRevokeOld = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok1}` },
  });
  assert(afterRevokeNew.status === 200, "Key 2 token must keep succeeding after Key 1 revocation");
  assert(
    afterRevokeOld.status === 401 && afterRevokeOld.json.error === "unknown_kid",
    `revoked Key 1 token must return 401 unknown_kid, got ${afterRevokeOld.status} ${JSON.stringify(afterRevokeOld.json)}`
  );
  console.log(
    `[PASS] Zero-downtime rotation  : overlap Key1+Key2 both 200 OK -> revoke Key1 -> Key2=200 OK, Key1=401 (${afterRevokeOld.json.error})`
  );

  // 3. Adversarial HTTP 400 checks on `/auth/login` (malformed JSON, empty, whitespace, invalid UTF-8, `null`, array, duplicate key).
  for (const badBody of ["", "   \t\n ", Buffer.from([0x7b, 0xff, 0x7d]), "{bad json", "null", "[]", '{"a":1,"a":2}']) {
    const rBadLogin = await httpRequest({
      port,
      method: "POST",
      path: "/auth/login",
      headers: { "Content-Type": "application/json" },
      body: badBody,
    });
    assert(
      rBadLogin.status === 400 && rBadLogin.json.error === "malformed_json",
      `expected 400 malformed_json for login body, got ${rBadLogin.status}`
    );
  }
  console.log(
    `[PASS] Malformed login 400s    : empty, whitespace, invalid UTF-8, bad JSON, null, array & duplicate-key login bodies rejected cleanly (7/7 HTTP 400)`
  );

  // 4. Adversarial HTTP 401 rejection checks (all over live HTTP).
  const loginExpired = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ exp: serverNowSec() }),
  });
  const { token: tokExpired } = extractSessionCookie(loginExpired.headers["set-cookie"]);
  const rExpired = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tokExpired}` },
  });
  assert(rExpired.status === 401 && rExpired.json.error === "token_expired", "expired must return 401");

  const loginFracExp = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ exp: 1_798_003_600.5 }),
  });
  const { token: tokFracExp } = extractSessionCookie(loginFracExp.headers["set-cookie"]);
  const rFracExp = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tokFracExp}` },
  });
  assert(rFracExp.status === 401 && rFracExp.json.error === "invalid_exp", "fractional exp must return 401");

  const loginNbf = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ nbf: serverNowSec() + 60 }),
  });
  const { token: tokNbf } = extractSessionCookie(loginNbf.headers["set-cookie"]);
  const rNbf = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tokNbf}` },
  });
  assert(rNbf.status === 401 && rNbf.json.error === "token_not_yet_valid", "future nbf must return 401");

  const loginBadNbf = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ nbf: "tomorrow" }),
  });
  const { token: tokBadNbf } = extractSessionCookie(loginBadNbf.headers["set-cookie"]);
  const rBadNbf = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tokBadNbf}` },
  });
  assert(rBadNbf.status === 401 && rBadNbf.json.error === "invalid_nbf", "non-numeric nbf must return 401");

  const loginWrongAud = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ aud: "admin-console" }),
  });
  const { token: tokWrongAud } = extractSessionCookie(loginWrongAud.headers["set-cookie"]);
  const rWrongAud = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tokWrongAud}` },
  });
  assert(rWrongAud.status === 401 && rWrongAud.json.error === "audience_mismatch", "wrong aud must return 401");

  const loginWrongIss = await httpRequest({
    port,
    method: "POST",
    path: "/auth/login",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ iss: "rogue.internal" }),
  });
  const { token: tokWrongIss } = extractSessionCookie(loginWrongIss.headers["set-cookie"]);
  const rWrongIss = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tokWrongIss}` },
  });
  assert(rWrongIss.status === 401 && rWrongIss.json.error === "issuer_mismatch", "wrong iss must return 401");

  // Signed token with unsupported `"crit"` header extension.
  const critTok = signRawJwtInWasm(
    key2.skHandle,
    enc.encode(JSON.stringify({ alg: "LATSIG-V2", typ: "JWT", kid: key2.kid, crit: ["exp"] })),
    enc.encode(JSON.stringify({ sub: "x", iss: EXPECTED_ISS, aud: EXPECTED_AUD, exp: 1_798_003_600 }))
  ).token;
  const rCrit = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${critTok}` },
  });
  assert(rCrit.status === 401 && rCrit.json.error === "unsupported_crit", "crit header must return 401");

  const validHdrBytes = enc.encode(JSON.stringify({ alg: "LATSIG-V2", typ: "JWT", kid: key2.kid }));

  // Verify exact u64::MAX timestamp precision (no IEEE-754 rounding to 2^64).
  const maxExpTok = signRawJwtInWasm(
    key2.skHandle,
    validHdrBytes,
    enc.encode(
      `{"sub":"x","iss":"${EXPECTED_ISS}","aud":"${EXPECTED_AUD}","exp":18446744073709551615}`
    )
  ).token;
  const maxExpVerdict = verifyJwtCookieInWasm(maxExpTok, serverNowSec());
  assert(
    maxExpVerdict.ok === true && maxExpVerdict.claims.exp === 18446744073709551615n,
    "exact u64::MAX exp must pass and preserve exact 18446744073709551615n precision"
  );

  // Signed tokens with IEEE-754-rounding fractional exp and underflowing iat (raw JSON token grammar check).
  const roundFracExpTok = signRawJwtInWasm(
    key2.skHandle,
    validHdrBytes,
    enc.encode(
      `{"sub":"x","iss":"${EXPECTED_ISS}","aud":"${EXPECTED_AUD}","exp":1798003600.0000000000000000001}`
    )
  ).token;
  const rRoundFracExp = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${roundFracExpTok}` },
  });
  assert(
    rRoundFracExp.status === 401 && rRoundFracExp.json.error === "invalid_exp",
    "IEEE-754 rounding fractional exp must return 401 invalid_exp"
  );

  const underflowIatTok = signRawJwtInWasm(
    key2.skHandle,
    validHdrBytes,
    enc.encode(
      `{"sub":"x","iss":"${EXPECTED_ISS}","aud":"${EXPECTED_AUD}","iat":1e-400,"exp":1798003600}`
    )
  ).token;
  const rUnderflowIat = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${underflowIatTok}` },
  });
  assert(
    rUnderflowIat.status === 401 && rUnderflowIat.json.error === "invalid_iat",
    "underflowing scientific-notation iat must return 401 invalid_iat"
  );

  // Signed token with invalid UTF-8 bytes in payload.
  const badUtf8Tok = signRawJwtInWasm(
    key2.skHandle,
    validHdrBytes,
    new Uint8Array([0x7b, 0xff, 0xfe, 0x7d])
  ).token;
  const rBadUtf8 = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${badUtf8Tok}` },
  });
  assert(rBadUtf8.status === 401 && rBadUtf8.json.error === "invalid_utf8", "invalid UTF-8 payload must return 401");

  // Signed token with nested duplicate JSON key and lone UTF-16 surrogate in payload.
  const nestedDupTok = signRawJwtInWasm(
    key2.skHandle,
    validHdrBytes,
    enc.encode(`{"iss":"${EXPECTED_ISS}","aud":"${EXPECTED_AUD}","exp":1798003600,"m":{"x":1,"x":2}}`)
  ).token;
  const rNestedDup = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${nestedDupTok}` },
  });
  assert(
    rNestedDup.status === 401 && rNestedDup.json.error.startsWith("malformed_payload:duplicate_json_key:"),
    "nested duplicate JSON key must return 401"
  );

  const loneSurrTok = signRawJwtInWasm(
    key2.skHandle,
    validHdrBytes,
    enc.encode(`{"sub":"\\uD800","iss":"${EXPECTED_ISS}","aud":"${EXPECTED_AUD}","exp":1798003600}`)
  ).token;
  const rLoneSurr = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${loneSurrTok}` },
  });
  assert(
    rLoneSurr.status === 401 && rLoneSurr.json.error === "malformed_payload:lone_high_surrogate",
    "lone UTF-16 surrogate must return 401"
  );

  // Tampered cookie payload
  const tok2Parts = tok2.split(".");
  const tamperedPayloadB64 = b64urlEncode(
    enc.encode(
      dec.decode(b64urlDecodeStrict(tok2Parts[1])).replace("models:invoke", "admin:superuser")
    )
  );
  const rTampered = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok2Parts[0]}.${tamperedPayloadB64}.${tok2Parts[2]}` },
  });
  assert(rTampered.status === 401 && rTampered.json.error === "invalid_signature", "tampered payload must return 401");

  // Flipped signature bit
  const flippedSig = b64urlDecodeStrict(tok2Parts[2]).slice();
  flippedSig[42] ^= 0x01;
  const rFlipped = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${tok2Parts[0]}.${tok2Parts[1]}.${b64urlEncode(flippedSig)}` },
  });
  assert(rFlipped.status === 401 && rFlipped.json.error === "invalid_signature", "flipped sig bit must return 401");

  // Non-canonical base64url trailing pad bit (header is 83 bytes => 83 % 3 == 2 => 2 pad bits)
  assert(b64urlDecodeStrict(tok2Parts[0]).length % 3 === 2, "expected header len % 3 == 2");
  const lastIdx = B64URL.indexOf(tok2Parts[0][tok2Parts[0].length - 1]);
  const nonCanonicalHdr = tok2Parts[0].slice(0, -1) + B64URL[lastIdx ^ 1];
  const rNonCanon = await httpRequest({
    port,
    method: "GET",
    path: "/api/protected",
    headers: { Cookie: `session=${nonCanonicalHdr}.${tok2Parts[1]}.${tok2Parts[2]}` },
  });
  assert(
    rNonCanon.status === 401 && rNonCanon.json.error.startsWith("invalid_base64url:"),
    `non-canonical base64url must return 401, got ${rNonCanon.status} ${JSON.stringify(rNonCanon.json)}`
  );

  // Missing cookie
  const rMissing = await httpRequest({ port, method: "GET", path: "/api/protected" });
  assert(rMissing.status === 401 && rMissing.json.error === "missing_cookie", "missing cookie must return 401");

  console.log(
    `[PASS] Adversarial HTTP 401s   : expired, frac-exp, rounding-frac-exp, underflow-iat, future-nbf, bad-nbf, wrong-aud, wrong-iss, crit-hdr, bad-utf8, nested-dup-json, lone-surrogate, tampered-payload, flipped-sig, non-canonical-b64url & missing-cookie (16/16 rejected with 401)`
  );
} finally {
  await new Promise((r) => server.close(r));
  for (const k of [key1, key2]) {
    if (!k) continue;
    if (k.vkHandle) {
      assert(wasm.free_vk(k.vkHandle) === 0, "shutdown free_vk failed");
      k.vkHandle = 0;
    }
    if (k.skHandle) {
      assert(wasm.free_sk(k.skHandle) === 0, "shutdown free_sk failed");
      k.skHandle = 0;
    }
  }
  const memAfter = memView();
  let survivingSlices = 0;
  for (const k of [key1, key2]) {
    if (!k) continue;
    try {
      for (let off = 0; off <= 24; off += 8) {
        survivingSlices += countOccurrences(memAfter, k.seedScanCopy.subarray(off, off + 8));
      }
      survivingSlices += countOccurrences(memAfter, k.seedScanCopy);
    } finally {
      k.seedScanCopy.fill(0);
    }
  }
  assert(
    survivingSlices === 0,
    `expected 0 surviving seed bytes in WASM linear memory on shutdown, found ${survivingSlices}`
  );
  console.log(
    `[PASS] Clean shutdown & scrub  : HTTP server closed, all WASM handles freed, 0 seed residue in linear memory & host buffers scrubbed`
  );
}
