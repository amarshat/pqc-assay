# Target: the C under verification

The implementation being verified is **vendored and pinned** here so the proof is reproducible
against an exact, unmodifiable snapshot.

## Note on PQClean's deprecation (2026-06)
PQClean announced it will be archived read-only in **July 2026** (recommending the
[PQ Code Package](https://github.com/pq-code-package) for maintained PQC). **This does not affect
Assay:** the target files are vendored into this directory (committed, SHA-256 recorded) and built
locally, so nothing here fetches PQClean at build/CI time; and the pinned commit `202a8f9` remains
readable even after the repo is archived. This `reduce.c` is PQClean's re-namespaced copy of the
CRYSTALS-Dilithium reference implementation. **It is not byte-identical to upstream** (a claim this
file used to make): PQClean writes the Montgomery step as
`t = (int32_t)((uint64_t)a * (uint64_t)QINV);` while `pq-crystals/dilithium/ref/reduce.c` writes
`t = (int64_t)(int32_t)a*QINV;`. The two agree on the low 32 bits, which is all either uses, and the
doc comments carrying findings OF-1 and OF-2 do appear in both. Checked 2026-08-23 against upstream
`master` and against 200,000 random 64-bit inputs plus the endpoints, 0 disagreements
`pq-crystals/dilithium/ref/reduce.c`. So the verification targets the canonical Dilithium reference
shared by PQClean, PQ Code Package's `mldsa-native`, and liboqs — not a single dying distribution.
The natural v2 target (optimized ≡ reference) is **PQ Code Package `mldsa-native`**.

## ML-DSA target
- Source: **PQClean** reference ML-DSA (ML-DSA-44), the `clean` C implementation.
- Subsystem: the **modular-reduction primitives** in `reduce.c`, both transforms in `ntt.c`
  (`ntt`, `invntt_tomont`), and `poly_pointwise_montgomery` from `poly.c` (vendored 2026-09-26 for
  ROADMAP v4 O7). The reduce layer came first because everything else depends on it.
- `poly.c` pulls `rounding.h`, `symmetric.h` and `fips202.h` for **declarations only**. Those `.c`
  files are not vendored and not compiled, so the bitcode carries undefined externals for functions
  the proof never calls. From `poly.c`, `poly_pointwise_montgomery`, `poly_add` (in the aliasing
  form `c == a` the accumulator uses) and `poly_reduce` are verified; the rest is present but
  unproven.
- `polyvec.c` and `polyvec.h` vendored 2026-10-04 for ROADMAP v4 (one row of `A*y`), verbatim from
  raw.githubusercontent.com at the pinned commit, `#include`d into the same translation unit by
  `scripts/build_bitcode.sh`. SHA-256: `polyvec.c`
  `461a4b048c84c27e73daa7b9aaec94942cdcead3ea55dca5cac63bcf4f443d96`, `polyvec.h`
  `7fc533b6536819f5d52b31c7a4fa29d15d1f0804138b4ea82ff42bd6a8aaffdf` (also pinned in
  `scripts/check_target_identity.sh`). Verified from it: `polyvecl_pointwise_acc_montgomery`,
  `polyvec_matrix_pointwise_montgomery`, `polyvecl_ntt`, `polyveck_ntt`, `polyvecl_invntt_tomont`,
  `polyveck_invntt_tomont`, `polyveck_reduce`, `polyvecl_pointwise_poly_montgomery` and
  `polyveck_pointwise_poly_montgomery` (non-aliasing). From `poly.c`, also `poly_ntt` and
  `poly_invntt_tomont`.
- `sign.c`, `sign.h` and `packing.h` vendored 2026-10-21 from the same directory, and `randombytes.h`
  from PQClean's `common/` at the same commit, verbatim, for the composition proof of verification
  (`proof/saw/sign_compose.saw`). SHA-256: `sign.c`
  `474d7a8c33b45a5e19d9f8a76f501c7ecaa6ca667171a0f40942c71456cbbec2`, `sign.h`
  `b1157ba9d0fc7bd89029e77311373c294e52587a32c497c1bdd3c58d9c7fe964`, `packing.h`
  `55eded057c9d78299e169ff5329915dc3beba291634186ca69f445c71167b5ea`, `randombytes.h`
  `7ae401d4d5eeb41bfa738d1281d57da3f78f915ca94388d89f4f33cbe6a3fe1e` (pinned in
  `scripts/check_target_identity.sh`). `packing.c`, `rounding.c` and `fips202.c` are still not
  vendored; their functions are assumed specs in that proof (A-SIGN).
- The `reduce.c` translation unit defines four functions:
  | Function | Signature | What it does |
  |---|---|---|
  | `..._montgomery_reduce` | `int32_t(int64_t a)` | Montgomery reduction: `r ≡ a·2⁻³² (mod Q)`, `−Q<r<Q`, for `−2³¹·Q ≤ a ≤ Q·2³¹` |
  | `..._reduce32` | `int32_t(int32_t a)` | Barrett-style reduction: `r ≡ a (mod Q)`, `−6283008 ≤ r ≤ 6283008`, for `a ≤ 2³¹−2²²−1` |
  | `..._caddq` | `int32_t(int32_t a)` | Conditional add: `a + (a>>31 & Q)` (adds Q iff `a` negative) |
  | `..._freeze` | `int32_t(int32_t a)` | `caddq(reduce32(a))` → canonical representative in `[0, Q)` |
  (symbol prefix: `PQCLEAN_MLDSA44_CLEAN_`)
- **First proof target (recommended):** `montgomery_reduce` — it is the reduction the forward NTT
  actually calls in its butterflies, so it is "the modular reduction the NTT relies on" per
  docs/ROADMAP.md, and it is fully self-contained (single `int64_t → int32_t`, no memory, no loops).
  *Pending the human's confirmation of which function to target (see checkpoint 2 in the session).*

## RECORD BEFORE PROVING (do not skip)
- Upstream repo URL: https://github.com/PQClean/PQClean
- Commit hash: `202a8f96315f9ed219387a50f7e40d04af037ea8` (committed 2026-05-14)
- Path within repo: `crypto_sign/ml-dsa-44/clean/`
- Date identified: 2026-06-01
- Date vendored: 2026-06-01 (into `target/pqclean/`, verbatim from the pinned commit)
- Files vendored (the exact compile closure for `reduce.c`), with SHA-256 for integrity:
  - `reduce.c`  (the primitives) — `8f57fd817a50d4e9d0e6f719da352ad503ac0bacf76ea492a7f3885520857af9`
  - `reduce.h`  (prototypes + `MONT = -4186625`, `QINV = 58728449`) — `c56a083ce9ea4da55a17e9c2f2da74e7277cdede5b2f8e758e441ff9e0813863`
  - `params.h`  (defines `Q = 8380417`, `N = 256`; self-contained, no further includes) — `0210251cea61d26e49b2dad16c4ed86d65474fbffa54c61af7a22c677ddd3cd2`
  - `LICENSE`   (CC0 dedication, kept alongside) — `5d7798eec4d8c8ef0a72dfe805ec54dfd7b212d3928bf9695fda4095d22829ab`
  - `ntt.c`     (forward NTT + invntt + 256-entry `zetas` table) — `c9fd2b30ef1175f2c66b14c4385a68b22bf500e8349c16d0b5fe1fecf31e5470`
  - `ntt.h`     (prototypes for `ntt` / `invntt_tomont`) — `72e60747ac88f6e3dc9ea7b7b67aed3fa120633bb1e2acfc9a9db948069cecf1`
- Build note: `ntt()` calls `montgomery_reduce`, so `scripts/build_bitcode.sh` compiles a single
  translation unit that `#include`s both `reduce.c` and `ntt.c` (wrapper in `build/`, vendored files
  unedited) — there is no `llvm-link` in the toolchain.
- License of vendored code: **Public Domain (CC0)** — per the per-directory `LICENSE`:
  > Public Domain (https://creativecommons.org/share-your-work/public-domain/cc0/)
  `reduce.c`/`reduce.h`/`params.h` carry no per-file copyright header. The LICENSE's Keccak/AES
  public-domain attribution note does **not** apply to these files. CC0 imposes no attribution or
  header-retention obligation; we keep the `LICENSE` file alongside the vendored code regardless.
- Upstream provenance (per `crypto_sign/ml-dsa-44/META.yml`): the `clean` implementation tracks
  pq-crystals/dilithium commit `cbcd8753a43402885c90343cd6335fb54712cda1`, imported via
  mkannwischer/package-pqclean tree `69049406ed50d83a792f2fa67f6c088dbd0e335e`.

## ML-KEM target (go-wide, vendored 2026-07-14 into `target/pqclean-mlkem/`)

Second algorithm through the same pipeline (reviewer advice on paper-1: two algorithms with a
reusable pipeline beat one deep). Same repo, same pinned commit as the ML-DSA target.

- Upstream repo URL: https://github.com/PQClean/PQClean
- Commit hash: `202a8f96315f9ed219387a50f7e40d04af037ea8` (same pin as above)
- Path within repo: `crypto_kem/ml-kem-512/clean/`
- Date vendored: 2026-07-14 (verbatim, fetched per-file from raw.githubusercontent.com at that hash)
- Files vendored (the compile closure for `ntt.c`), with SHA-256:
  - `ntt.c`     (forward NTT + invntt + basemul + 128-entry signed `zetas`) — `835f1a855990217c4ee0b910631a0d6d29221da936817089172f5250ed0147ea`
  - `ntt.h`     — `b3920d95d1ec5e4151fffee4a5af83c7707655bae7095dcfd247556ee452eb3f`
  - `reduce.c`  (`montgomery_reduce` R=2^16, `barrett_reduce` shift 26) — `b3747f6e4175037781b16f8f299b004412512636029ac1b6ee8f8e9ed0185c71`
  - `reduce.h`  (`MONT = -1044`, `QINV = -3327`) — `264f6e3c6d96ff8d2ad4bf97b9642e318ba6c11f90bcf3744b6fb335c38b89c0`
  - `params.h`  (`KYBER_Q = 3329`, `KYBER_N = 256`) — `db7c409f864ebf0864051516e18515081b3fbc9fa932b2a53c3d10b3287610f4`
  - `LICENSE`   (CC0, byte-identical to the ML-DSA directory's) — `5d7798eec4d8c8ef0a72dfe805ec54dfd7b212d3928bf9695fda4095d22829ab`
- Upstream provenance (per `crypto_kem/ml-kem-512/META.yml`): the `clean` implementation tracks
  pq-crystals/kyber commit `10b478fc3cc4ff6215eb0b6a11bd758bf0929cbd`, imported via
  mkannwischer/package-pqclean tree `85197ff`.
- Scope note: only the NTT compile closure is vendored (ntt/reduce/params); Keccak and the KEM
  layer are out of scope, so the LICENSE's Keccak/AES attribution note does not apply to any
  vendored file here either.
- Width note (why this target doubles as a boundary datum): ML-KEM's reductions are 16-bit
  (Montgomery R=2^16 over q=3329, Barrett shift 26), far below the ~2^46 wide-Barrett wall measured
  on the RustCrypto ML-DSA side, so the reduce layer is expected to discharge with plain eager SMT.

## HQC target (vendored 2026-10-22 into `target/hqc/`)
- Source: the official HQC reference implementation, <https://gitlab.com/pqc-hqc/hqc>, tag
  `v5.0.0`, commit `f46e54222ffb76706678a9ec8a43cd2188a12ab1` (the code that followed HQC's selection
  by NIST in March 2025). Not PQClean's HQC, which is older round-4 code with a different `gf2x.c`.
- Files, byte for byte: `src/ref/gf2x.c`, `gf2x.h`, `gf.c`, `gf.h` and `reed_solomon.c` as
  `target/hqc/`; `src/common/fft.h` and `crypto_memset.h` (declarations only, for
  `reed_solomon.c`); `src/ref/hqc-<p>/parameters.h`, `src/ref/hqc-<p>/reed_solomon.h` and
  `src/common/hqc-<p>/api.h` as `target/hqc/hqc-<p>/` for p = 1, 3, 5; `LICENSE` (public domain).
  SHA-256 pinned in `scripts/check_target_identity.sh`.
- Build: `make hqc` compiles `gf2x.c` once per parameter set with `-I target/hqc/hqc-<p>`, `-O0 -g`.
  Nothing is edited or wrapped.
- Subsystem: polynomial multiplication in GF(2)[x] mod x^n - 1 (`schoolbook_mul`,
  `karatsuba_mul`, `reduce`, `vect_mul`), GF(2^8) arithmetic (`gf.c`), and Reed-Solomon encoding
  (`reed_solomon_encode`; the decoder's steps are proved against models since 2026-11-30, see
  A-HQC item 20), and Reed-Muller
  encoding (`src/ref/reed_muller.c` with `src/common/reed_muller.h` and `src/ref/data_structures.h`,
  added 2026-10-24; `reed_muller_decode` is vendored with it but not verified). `src/common/code.c`,
  `code.h` and `crypto_memset.c` (the concatenated encoder and its memset) are vendored for the
  `code_encode` proof. `src/common/fft.c` (the additive FFT `reed_solomon_decode` uses to find the
  error positions) is vendored byte for byte since 2026-12-01 for the decoder proofs (`make
  hqc-rsdec`). Sampling and the KEM layer are not vendored.
- AVX2 (vendored 2026-10-24 into `target/hqc/avx2/`): `src/x86_64/common/hqc-<p>/gf2x.c` and
  `parameters.h` for p = 1, 3, 5, and `src/x86_64/common/gf2x.h`, byte for byte from the same
  commit; SHA-256 pinned in `scripts/check_target_identity.sh`. `make hqc-avx` cross-compiles each
  for x86_64 at `-O0` and then rewrites three things in the bitcode (never the C) with
  `scripts/hqc_avx_ir.py`; what and why is in `docs/ASSUMPTIONS.md`, A-HQC item 12.

## Rules
- Never edit vendored C silently. If SAW needs a transformation (e.g. isolating a function),
  document exactly what and why here, and prefer a wrapper over an edit.
- When vendored, the files go under `target/pqclean/` (ML-DSA), `target/pqclean-mlkem/` (ML-KEM) or
  `target/hqc/` (HQC) and are treated as read-only.

## HQC additive-FFT multiplier target (vendored 2026-10-25 into `target/hqc-fft/`)
- Source: the artifact of "HQC with additive FFT" (Chen, Chiu, Peng, Yang, TCHES 2026, ePrint
  2026/014), <https://github.com/ChunTaoPengim/HQC_with_addFFT_tches2026>, commit
  `c94c84dbaaa5b2d92ce15ce1ac8966e1fa9e1d43`, public domain (`UNLICENSE`, vendored alongside).
- Files, byte for byte: every `.c` and `.h` of `bitpolymul/gf264_ref/ref/` as
  `target/hqc-fft/gf264_ref/` (18 files, plus the licence): the portable reference of the GF(2^64)
  Frobenius additive-FFT multiplier whose AVX2 and NEON variants the artifact deploys for x86-64 and
  Apple M1. SHA-256 pinned in `scripts/check_target_identity.sh`.
- Entry points under proof: `polymul_280U64_input` and `polymul_280U64_mul` (hqc-1: 280 words in,
  560 out), `polymul_576U64_*` (hqc-3), and the functions they call: `bc_1`/`ibc_1` (basis
  conversion), `encode_64`/`decode_64`, `btfy_64`/`ibtfy_64` (the butterflies over the Cantor
  basis), `gf264v_mul` and the `karat_mult_*` ladder for the words above the FFT size.
- Build: `make hqc-fft-bitcode` compiles the ten `.c` files with the Homebrew `llvm@22` clang at
  `-O0 -g` for the host and links them with `llvm-link`. Nothing is edited or wrapped.
- HQC integration, `target/hqc-fft/hqc_wiring/` (vendored 2026-10-30, same commit): byte for byte,
  `hqc-fft/src/cachekey/gf2x.c` and `gf2x.h` (the artifact's `vect_mul`: pad, transform, multiply,
  `ring_reduce`), and for each set `hqc-fft/src/ref/hqc-<p>/parameters.h` and
  `hqc-fft/src/common/hqc-<p>/api.h` as `hqc_wiring/hqc-<p>/` (the include path of the artifact's
  `fft_ref` build). Git blob hashes checked against the upstream tree at vendoring; SHA-256 pinned in
  `scripts/check_target_identity.sh`. The artifact links this file against its AVX2/NEON GF(2^64)
  multipliers, and its portable build against a different multiplier (`lib/bitpolymul_ref`); we link it
  against `gf264_ref`, which has the same interface (`build/hqc-fft/wire_<p>.bc`, compiled with the
  artifact's `-Wno-error=incompatible-pointer-types`, needed at hqc-5). Nothing is edited.
- Decapsulation (vendored 2026-10-31 into `target/hqc/kem/`): `src/common/kem.c`,
  `src/ref/vector.c`, `vector.h`, `parsing.c`, `parsing.h`, `hqc.h`, `src/common/symmetric.h` and
  `lib/fips202/fips202.h`, byte for byte from the same commit; SHA-256 pinned in
  `scripts/check_target_identity.sh`. `make hqc-decaps` compiles `kem.c`, `vector.c`, `parsing.c`
  and `crypto_memset.c` as one unit for x86_64 at `-O0` (the reference headers include
  `immintrin.h`). Nothing is edited; the CVE-shaped mutants are sed copies in `build/`.

## HQC v5.1.0 decapsulation (vendored 2026-10-31 into `target/hqc-5.1/`)
- Source: <https://gitlab.com/pqc-hqc/hqc>, tag `v5.1.0` (released 2026-10-26), commit
  `06567ccbad10580d78dd7863b15d23f41076d57f`.
- Files, byte for byte: `src/common/hqc-kem.c`, `src/ref/vector.c`, `vector.h`, `parsing.c`,
  `parsing.h`, `hqc.h`, `data_structures.h`, `src/common/symmetric.h`, `crypto_memset.c`,
  `crypto_memset.h`, `randombytes.h` and `lib/fips202/fips202.h` as `target/hqc-5.1/kem/`;
  `src/ref/hqc-<p>/parameters.h` and `src/common/hqc-<p>/hqc-kem.h` as `target/hqc-5.1/hqc-<p>/`;
  `LICENSE`. SHA-256 pinned in `scripts/check_target_identity.sh`.
- Added 2026-12-18 (same commit), byte for byte, for the witness harness only
  (`proof/hqc51/witness/`; no proof uses them, SHAKE256 stays assumed): `src/common/symmetric.c` and
  `lib/fips202/fips202.c` as `target/hqc-5.1/kem/`. The upstream `symmetric.h` and `fips202.h` at this
  commit are byte-identical to the vendored copies.
- Build: `make hqc-decaps51` compiles `hqc-kem.c`, `vector.c`, `parsing.c` and `crypto_memset.c` as
  one unit for x86_64 at `-O0`. Nothing is edited; the mutants are sed copies in `build/`.
- Decoder (vendored 2026-12-02, same commit), byte for byte: `src/ref/gf.c`, `gf.h`,
  `reed_solomon.c`, `reed_muller.c`, `src/common/reed_muller.h`, `code.c` and `code.h` as
  `target/hqc-5.1/code/`, and `src/ref/hqc-<p>/reed_solomon.h` (the syndrome and evaluation tables)
  as `target/hqc-5.1/hqc-<p>/`. SHA-256 pinned in `scripts/check_target_identity.sh`. They differ
  from v5.0.0: the field is GF(2)[x]/(0x11B) with primitive element 3 (v5.0.0: 0x11D and 2); the
  Reed-Muller encoder and decoder number the bits of each byte the other way round (the decoder
  reads bit `bit ^ 7`); the Reed-Solomon decoder evaluates sigma directly at the k message
  positions instead of the additive FFT (`fft.c` is gone), computes error values by Forney's
  formula with one batch inversion, and corrects only the message bytes. `code.c` is unchanged.
  Verified: see docs/ASSUMPTIONS.md, A-HQC51-CODE.
- The v5.1.0 multiplier sources (`src/ref/gf2x.c`, `gf2x.h`, and `src/x86_64/common/hqc-<p>/gf2x.c`
  with `gf2x.h`) are byte-identical to the v5.0.0 files in `target/hqc/` and `target/hqc/avx2/`.
- Decryption (vendored 2026-12-05, same commit), byte for byte: `src/ref/hqc.c` as
  `target/hqc-5.1/kem/hqc.c` (`hqc_pke_keygen`, `hqc_pke_encrypt`, `hqc_pke_decrypt`), and
  `src/ref/gf2x.c`, `gf2x.h` as `target/hqc-5.1/code/` (identical to `target/hqc/gf2x.c`, `gf2x.h`).
  SHA-256 pinned in `scripts/check_target_identity.sh`. Verified (keygen, encryption, decryption): see
  docs/ASSUMPTIONS.md, A-HQC51-CODE.
