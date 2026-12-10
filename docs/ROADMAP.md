# Roadmap

The whole strategy is **depth, scoped tight**. One finished proof beats three half-built ones.

## Where things stand (2026-12-10)

The sections below are a log in the order the work happened; this is the summary.

**ML-DSA-44 (PQClean reference C).** The chain runs from the C to `R_q`: `reduce.c`, the forward
and inverse NTT on signed inputs, the NTT-based multiply, the `A*y` / `A*s1` rows and verification's
`A*z - c*t1*2^13` row. `sign.c` key generation, verification and signing (one and two passes of the
rejection loop) are proved to compose those functions as `MLDSA_Sign.cry` says, with hashing,
sampling, packing and hints assumed (A-SIGN). Signed-overflow freedom on a normal build is
mechanized for the forward NTT and the polynomial layer, argued for the inverse NTT.

**Change of direction.** Apple's `corecrypto` verification (May 2026, same toolchain) already covers
ML-DSA signing end to end on Apple's code: its `ccmldsa/sign.saw` verifies the signing loop with a
cutpoint invariant for any number of iterations up to its counter bound, and verifies Keccak and
the samplers that we take as assumed specs. Our ML-DSA composition is a weaker result on a different
target, so further ML-DSA work is no longer the main line. It stays in the tree, gated, and the
known extension (SAW 1.5.1 has the same cutpoint mechanism, so signing for every number of passes
is reachable) is recorded but not scheduled.

**HQC (new main line).** HQC was selected by NIST in March 2025 and we found no proof of its
reference arithmetic (the nearest work covers optimized assembly for the decoder's additive FFT).
`target/hqc/` vendors HQC v5.0.0's `gf2x.c`. For all three parameter sets, `make hqc` (SAW) proves
`vect_mul` equal to `vmul`, a Karatsuba model folded mod x^n - 1. `make hqc-isabelle` proves `vmul`
is multiplication in GF(2)[x]/(x^n - 1) for inputs of degree below n, with no oracle (A-HQC). The
Isabelle side rests on two generic lemmas: `kstep_correct` (one Karatsuba level over correct
products is correct) and `fold_correct`. Next, in order:

**HQC v5.1.0 (2026-12-01 to 2026-12-10).** `target/hqc-5.1/` vendors the current reference release
(field 0x11B). SAW proves the vendored `reed_solomon_encode`, the Reed-Solomon and Reed-Muller decoders,
`code_decode`, `hqc_pke_keygen`, `hqc_pke_encrypt` and `hqc_pke_decrypt` equal to Cryptol models, and a
glue function running keygen, encryption and decryption in sequence equal to the lifted round-trip
model; SHAKE256 and the samplers are uninterpreted (A-HQC51-CODE). Isabelle proves the decoders correct
up to t errors, the encoder writes a codeword, and the byte lemma, giving
`Inst51_Close.rt51_inst_hqc1/3/5`: the round trip returns every message when the sampled vectors have
degree below n and at most t Reed-Muller blocks decode wrongly, stated on the same named Cryptol
definitions (`Inst51.cry`) the SAW postcondition uses. One step is matched by reading: the vendored
Berlekamp-Massey spec is entered after its equality to the split form and the split form's spec are
proved in one SAW run on one bitcode file. Not done: the probability of the decoding condition, the KEM
around the PKE, v5.0.0 Reed-Solomon correctness. `make hqc51-decrypt` and `make hqc51-final-isabelle`
are out of band (hqc-5 `vect_mul` up to 20 GB).

**HQC, the AVX2 implementation (2026-10-24).** `target/hqc/avx2/` vendors the x86_64 `gf2x.c` of
the same release, the code deployments run. `make hqc-avx` (SAW) proves its `vect_mul` equal to a
Toom-3 / multi-way Karatsuba model down to `pclmulqdq`, for all three parameter sets, with mutants
at every level. `make hqc-isabelle` proves the three models are multiplication mod x^n - 1
(`AVX_P<p>.vmulA_correct`, oracle-free), so the reference and AVX2 `vect_mul` agree on every
input of degree below n. Verifying it found
an out-of-bounds read in `toom_3_mult` (hqc-1 and hqc-3; benign in effect), reported to the HQC
team by email on 2026-10-24 (A-HQC item 12 describes the slack the proof needs; "Open findings").
Done 2026-10-24: the AVX2 proofs rerun with all-ones poison lanes (then `make hqc-avx-poison`, all three
sets pass). Done 2026-10-25, after an outside review: the gated AVX2 proof is of the repaired hqc-1/3
source (the maintainers' one-line fix) without slack, and every poison lane is a fresh symbolic
global rather than a constant, so lane independence is proved, not sampled; the as-shipped source
with slack moved to `make hqc-avx-asis`. Next: either the decoders or the additive-FFT multiplier of Chen, Chiu, Peng
and Yang (TCHES 2026, ePrint 2026/014; public-domain artifact with portable reference C), whose
SAW half fits this pipeline and whose Isabelle half needs the subspace-evaluation math.

Standing milestone (set 2026-10-24, from a public challenge after the AVX2 result): the additive-FFT
multiplier of Chen, Chiu, Peng and Yang (TCHES 2026, ePrint 2026/014), in two parts, in this order.
(1) Prove that the additive FFT and the CRT reconstruction compute exactly binary polynomial
multiplication modulo x^n - 1 for every valid HQC input (the Cryptol model and its Isabelle proof).
(2) Prove that the actual C, including its GF(2^64) arithmetic and memory operations, implements
that model (SAW, stage by stage, reference variant first, then AVX2). Started 2026-10-25 with the
SAW layer, because it is the deterministic part and it produces the model part (1) needs:
`target/hqc-fft/gf264_ref` vendored; by 2026-10-26 every routine and the entry points at all three
HQC lengths are proved against the Cryptol model (`make hqc-fft`, `hqc-fft-3`, `hqc-fft-5`; per-script
results in A-HQC-FFT item 3; rerun 2026-10-27 on the repaired `decode_64` with linked specifications: 762 s and 5724 s on the M4 Pro, 14158 s on the M2 Max; since 2026-10-28 `decode_64` at hqc-3/5 is one contract in 32-byte runs, linked like the rest). The heavy goals were the
F2-linear maps (`encode_64` via a `linear_map_x8` override under z3; `decode_64` under rme with a
`transpose_8x8` override, as one contract of 32-byte runs at hqc-3/5: 4515 s and 10077 s) and the basis
conversions (closed-form division layers; 18 GB at hqc-5). Part (1) in Isabelle, done 2026-10-30 for
the three entry points (`make hqc-fft-isabelle`; A-HQC-FFT item 10): `mulT`, `mulT3`, `mulT5` of the
input transforms are the products of the operands; the abc lemmas `encode == encodeIdx`,
`decode == decodeIdx` it first used are proved in Isabelle as well (A-HQC-FFT item 12), so the
theorems have no hypothesis beyond the degree bound. Done 2026-10-30 (A-HQC-FFT item 11): the artifact's
`vect_mul`, linked against `gf264_ref`, equals `vmulF1/3/5` (SAW, `make hqc-fft-wire`), and
`vmulF1/3/5_correct` (Isabelle) states that is `(a * b) mod (x^n - 1)` for inputs of degree below n.
Next: the AVX2 variant of the FFT multiplier.

1. Done 2026-10-22: `gf.c` (SAW, z3) and Reed-Solomon encoding for all three parameter sets
   (SAW, rme, a property spec). Done 2026-10-24: Reed-Muller encoding for all three sets (SAW, z3,
   the affine-function property of RM(1,7)) and `code_encode` on top of both encoders, so the
   encoder of the concatenated code is verified against the defining properties of both codes.
   Solver study on the hqc-1 schoolbook leaf (`make hqc-solvers`, 600 s cap): on an otherwise idle
   Apple M4 Pro (24 GB, macOS 15.8, 2026-10-24) rme proves it in 4 s and abc, z3, yices and cvc5
   return nothing in 600 s; bitwuzla, measured on the M2 Max once the binary's `mpfr` was installed,
   also returns nothing in 600 s (the M4 Pro has no Homebrew, so bitwuzla does not load there). rme
   scaling (`make hqc-rme-scaling`, sizes 8, 9, 17, 18, 34, 35 words): 4, 7, 31, 37, 220, 362 s on the
   Source-level mutants (`make hqc-c-mutants`, 2026-10-24): five reference one-liners, four caught in
   147 to 159 s at their own level, the schoolbook one caught in 54 s with the leaf tactic swapped to
   abc (rme: no result in 1200 s); AVX2 karat_mult_1 mutant caught in 8 s with the same swap (rme: no
   result in 1200 s); the AVX2 prefix-XOR mutant no result from z3 in 1200 s, nor in 4 h on the M4 Pro,
   with symbolic inputs; caught in 364 s with both toom_3_mult inputs fixed to concrete values, the
   same concrete script passing on the unmodified C in 701 s (2026-10-25, A-HQC item 15).
   False-obligation solver study (2026-10-25, M2 Max, loaded): the flipped-bit specification is
   refuted by all six backends (rme 2 s); the one-term source mutant by abc 59 s, z3 108, yices 4,
   bitwuzla 4, and not by rme or cvc5 in 600 s (A-HQC item 6).
   rme scaling, continued:
   M2 Max (64 GB, not idle); 4, 6, 24, 30, 492 s on the idle M4 Pro, where the 35-word run was killed
   by the system (SIGKILL) at 517 s: on the M2 Max that run peaks at 30.8 GB resident
   (`/usr/bin/time -l`, 396 s), more than the M4 Pro has. `make hqc` on the idle M4 Pro: 21 min 30 s, exit 0.
2. Decoding (Reed-Muller, Reed-Solomon with its additive FFT), which is not linear and is the hard
   part.
   Done 2026-11-19: `reed_muller_decode` equals a step-for-step model at all three sets, helpers
   as proved overrides, and the model decodes every error-free block (SAW, bitwuzla,
   `make hqc-rmdec`, A-HQC item 19).
   Done 2026-11-29: the model corrects every error pattern of weight below 32 * n2/128 per block
   (Isabelle `rm_decode_correct`, `make hqc-rm-isabelle`, A-HQC item 19).
   Done 2026-11-30: the Reed-Solomon decoder steps other than `compute_roots` equal step-for-step
   models at all three sets (SAW, `make hqc-rsdec`, A-HQC item 20). `compute_elp` and
   `compute_error_values` did not finish as whole functions in hours of solver time, so they are
   proved in a split form generated from `reed_solomon.c`, one loop body at a time; that the split
   functions equal the originals is tested, not proved.
   Done 2026-12-01: `fft.c` vendored; `fft` and `compute_roots` proved against what they compute
   (sigma evaluated everywhere, error positions flipped exactly at the roots), `fft` by rme.
   `GF256.cry` and `RSDec.cry` made liftable by cryptol-to-isabelle. `reed_solomon_decode` (split
   form) equals the composed model `rsDecode`. The Isabelle theorem
   that the composed model corrects up to t errors, and the end-to-end decryption statement, were
   done for v5.1.0 (summary above); for v5.0.0 they are not done.

## v1 — the Montgomery-reduction primitive (DONE) + the reduce.c layer
- Delivered: `montgomery_reduce` in **PQClean's reference ML-DSA C**, proven end-to-end
  (C ≡ Cryptol via SAW; model ≡ independent FIPS-derived spec via Isabelle). `make verify` green.
- NB: `montgomery_reduce` is an *implementation device* the FIPS-204 NTT relies on (Montgomery
  reduction is not itself specified in FIPS 204) — not a "FIPS-numbered sub-algorithm". It is also
  parameter-set-independent (valid for ML-DSA-44/65/87) and the least bug-prone function in the stack.
  **This is a pipeline warm-up on third-party reference C, not an ML-DSA assurance milestone.**
- Rounding out the layer (DONE): both legs for `reduce32`, `caddq`, `freeze` (same translation unit) —
  SAW C ≡ Cryptol AND Isabelle model ≡ spec, no holes. `caddq`'s `(a>>31)&Q` is the branch-free
  signedness exercise `montgomery_reduce` isn't; `reduce32`'s Barrett output bound is a floor-division
  interval proof (and surfaced OF-2, a doc-comment off-by-one on its low end). `freeze` is compositional.
- Hard gate (composition soundness): `make lift-check` mechanizes the `cryptol-to-isabelle` step —
  regenerate the Isabelle model from the `.cry` SAW checks and diff against the committed theory, so
  the end-to-end chain has no eyeball-maintained link.
- Forward NTT C-to-model fidelity (DONE): SAW proves `ntt(a[256])` ≡ Cryptol `ntt` under
  two's-complement wrapping (`-fwrapv` bitcode), montgomery_reduce as an uninterpreted override.
  This is C ≡ Cryptol model, NOT C ≡ FIPS-204 transform, and it does NOT prove overflow-freedom.
  (FIPS functional correctness of the forward NTT is Tier 2 / v1.5, in progress.)

## v1.5 — forward NTT overflow-freedom + an Isabelle NTT spec
- The remaining, *cryptographically meaningful* part: prove every `montgomery_reduce` input stays in
  range and no intermediate overflows `int32` across all 256 coefficients / 8 levels — i.e. the
  **coefficient-bound composition** invariant (this is what the `-fwrapv` functional-equivalence proof
  deliberately sidesteps). Needs a montgomery_reduce output-bound (|t| < Q) carried through the
  butterflies under an input bound.
- This is the actual historical ML-DSA bug class (cf. ePrint 2026/1032's optimized-path overflow that
  survived KATs; Apple's missing-reduction InvNTT bug). It also needs an Isabelle FIPS-204 NTT spec
  (negacyclic, 8-level) validated against FIPS 204 Algorithms 41–42 — itself a substantial formalization.
- **Overflow-freedom: DONE in Isabelle (2026-06-11).** Theorem `ntt_overflow_free`
  (`spec/isabelle/Assay_Equivalence.thy`, no holes, `make verify` exits 0): for inputs within
  `+/-(2^31 - 2^27)`, the lifted model NTT keeps every coefficient within `+/-2080309256 < 2^31 - 1`
  through all 8 levels. The per-butterfly bounds (`sint_add/sub_inrange`, `butterfly_node_*_bound`)
  establish that **every int32 add/sub stays in range (no overflow)** and that every
  `montgomery_reduce` input stays in its (half-open) precondition — the **coefficient-bound
  composition** invariant the `-fwrapv` proof sidesteps. Done by induction over the 8 levels (one
  lemma `nttLevel_bounded`: a level grows `|coeff|` by `<= Q`, the montgomery output bound), NOT by
  SAW unrolling. Key device: a *total* invariant over all indices (OOB falls back to the last
  element, so we never reason about modular index bounds). The brute-force SAW attempt
  (~3000 obligations, did not complete) is preserved on branch `v1.5-saw-overflow-wip`.
- **C-side bridge (argued, not separately mechanized):** the SAW `-fwrapv` proof gives C ≡ model for
  all inputs; the Isabelle result shows the model does not wrap under the bound; the two bitcodes
  differ only in nsw poison, absent when no overflow occurs — so the reference C NTT is overflow-free
  (no signed-overflow UB) and equals the spec under the bound. Mechanizing this last bridge in SAW is
  what proved impractical; it is a standard, sound meta-level argument.
- **Forward-NTT FIPS functional correctness: DONE (2026-06-22), not yet CI-gated.** Theorem
  `fwd_ntt_correct` (`spec/isabelle/tier2/work/Negacyclic_Bridge.thy`, session `Tier2`, no `sorry`/`oops`,
  build exits 0): for `bounded w` and `k < 256`,
  `cf (nttFwdAllRef w) k = (sum j<256. cf w j * 1753^((2*brv8 k + 1)*j)) mod 8380417` — the lifted
  forward NTT computes the FIPS-204 negacyclic DFT coefficient at bit-reversed output index `brv8 k`.
  Stated about the SAW-anchored lifted model. Built from `fwd_as_bfly` (word seam) + the closed-form
  stage invariant `inv_form` (lower/upper recursion) + induction `applyN_inv`; self-contained, does not
  use the AFP recursive-FFT theorem. Next: wire `Tier2` into `make verify` / CI (currently ungated; the
  proof-hole grep excludes `tier2`).
- **Inverse NTT (fork 1): in progress.** See the fork-1 section below.

## fork 1 — complete the NTT (inverse NTT, then the -fwrapv seam)
Goal: extend the forward result to the **inverse** NTT (`invntt_tomont` = `mont * NTT^-1`,
folding the `256^-1` normalization), so the published chain covers forward **and** inverse rather
than the forward half only. Pieces, in order:
1. **Cryptol inverse model (DONE).** `invntt`/`invnttLevel`/`invf=41978` added to
   `model/cryptol/MLDSA_NTT.cry` (Gentleman-Sande, 8 levels, final `montgomery_reduce(invf*b)`).
   Round-trip `invntt(ntt(x)) = mont*x mod q` validated in Cryptol.
2. **SAW C ≡ Cryptol (DONE).** `proof/saw/mldsa_ntt.saw` proves the C `invntt_tomont` ≡ Cryptol
   `invntt` (mirror of the forward proof; `make saw` exits 0).
3. **Lift (DONE).** `cryptol-to-isabelle` regenerated; `make lift-check` green.
4. **Isabelle `invntt_bridge` (DONE).** montgomery `invntt` model ≡ FIPS-204 inverse transform mod q,
   the inverse mirror of `ntt_bridge`. `spec/isabelle/tier2/invwork/Inv_Mont_Bridge.thy`, session
   `Tier2_InvWork` (exit 0, no `sorry`/`oops`). Route A (self-contained closed form, no AFP locale):
   - montgomery `invntt` ≡ normal `nttInvAllRef` mod q + the `invf = mont²/256` scale
     (`Rcong_invcore` + `invntt_scale_bridge`);
   - normal `nttInvAllRef` ≡ the FIPS-204 inverse negacyclic DFT (`inv_ntt_correct`), via the
     Gentleman-Sande mirror of the forward closed form: `inv_as_bfly` (word seam) + `ginv_form`
     stage invariant + `ginv_lower`/`ginv_upper` recursion + `applyG_inv` induction, with the
     per-layer twiddle `gtwid_lo`/`gtwid_hi` reduced to the normal table via the bit-reversal
     identity `gz_brv`;
   - composed into `invntt_bridge`. Wired into `make verify` (`tier2-inv` target); the no-`sorry`
     CI grep already covers `spec/`. README claim table + `docs/ASSUMPTIONS.md` updated.
   - (Sub-step 1, `Tier2_Inv`/`Negacyclic_Inv.thy`, the AFP-locale negacyclic invertibility, was the
     route-B prerequisite; route A does not use it, so it is now optional/unused on the main chain.)
5. **Inverse overflow-freedom (DONE) + the `-fwrapv` no-UB seam (argued, as for the forward).** The
   Gentleman-Sande low legs are unreduced so a coefficient doubles each layer; under the input
   precondition `|coeff| < Q` (`bounded`, `B_0 = 8380416`) the eight layers stay within
   `2^8·B_0 = 2145386496 < 2^31` and the final scale reduces to `< Q`. Proven as `invntt_overflow_free`
   (`Tier2_InvWork`, exit 0; the analog of forward `ntt_overflow_free`), composing the per-layer
   doubling bounds (`invcore_bounded`, built on `gs_node_low_bound`/`gs_node_high_bound`, which encode
   the int32 no-overflow) with the final `montgomery_reduce(invf·.)` scale. The `|coeff| < Q` window is
   tight (`256·Q` would overflow) but matches the reduced inputs `invntt_tomont` is fed. Remaining: the
   `-fwrapv` ⇒ no-signed-overflow-UB bridge to the C is the SAME scoped/argued meta-step as the forward
   (not separately mechanized).

The forward+inverse chain is now the **complete-NTT** publication anchor (it closes the "no inverse /
one argued link" gap that drew the ePrint rejections); both directions are functional-correct AND
overflow-free in Isabelle, with the single argued `-fwrapv` ⇒ no-UB link shared by both.

6. **Forward functional theorem lifted to the signed centered window (DONE, 2026-08-01).**
   `ntt_signed_correct` (`spec/isabelle/tier2/signwork/Signed_Bridge.thy`, session `Tier2_Signed`, no
   sorry/oops/smt, in-session verified, gated in `make verify` via `tier2-signed`) extends the functional
   forward bridge from the non-negative `[0,Q)` input window (`ntt_bridge`) to the signed centered window
   `|coeff| < Q` (`ntt_bounded 8380416 w`), the inputs the deployed forward NTT actually receives
   (keygen/sign feed negative `s1`/`s2` coefficients). This closes the forward half of the `[0,Q)`
   functional restriction: on deployed centered inputs the forward now has BOTH overflow-freedom and
   functional model-to-spec equality. Cheap (~200 lines) because the abstract closed form `applyN_inv`
   needs no non-negativity and `mbfly0..7` are already on the signed view, so the fix was swapping
   `ntt_bridge`'s non-negative Rcong base for a reflexive one.

7. **Inverse functional theorem lifted to the signed centered window (DONE, 2026-08-02).**
   `invntt_signed_correct` (`spec/isabelle/tier2/invsignwork/Inv_Signed_Bridge.thy`, session
   `Tier2_InvSigned`, no sorry/oops/smt, in-session verified, gated in `make verify` via
   `tier2-invsigned`) is the inverse mirror: it lifts `invntt_bridge` from `[0,Q)` to the signed
   `|coeff| < Q` window (`ntt_bounded 8380416 w`) the same way. `invntt_scale_bridge` split into a
   sign-agnostic scale part (`invntt_scale_coeff` + `invf_scale_cong`) and one `[0,Q)`-locked step
   (`Rcong_invcore`); only the locked step was replaced, by the abstract route
   (`sf(invnttCore w) ≡ invBfly(sf w) mod q` via `mbfly_inv0..7` + reflexive base, then the abstract
   `applyG_inv`). So **both NTT directions are now functional-correct on the signed centered window the
   deployed code uses** (overflow-freedom was already there for both). This was the last remaining
   `[0,Q)` functional restriction in the whole NTT chain.

## v2 — verify a used-but-unverified implementation
**Target chosen by survey (2026-06-11): the RustCrypto `ml-dsa` crate.** Rationale over the earlier
`mldsa-native` plan: `mldsa-native` is a verification flagship (CBMC for the C, HOL-Light/s2n-bignum
for the asm, even an `isabelle/` proof dir), so re-doing it with SAW is redundant and finds nothing.
The RustCrypto `ml-dsa` crate is the opposite: the de-facto Rust ML-DSA crate (large supply-chain
reach), **explicitly never independently audited** (its own docs say so for all RustCrypto PQC), and
with a **history of advisories in non-trivial paths** — a timing side-channel in `decompose`
(RUSTSEC-2025-0144) and a correctness issue where verification accepted duplicate hint indices because a
`<` became `<=`, violating FIPS 204 (GHSA-5x2r-hc65-25f9). That last one is exactly the spec-conformance
class a verify-against-FIPS-204 pipeline checks, and it slipped in via a one-character change — evidence
the arithmetic is subtle enough to warrant independent machine-checking. SAW reaches Rust via `mir-json`
+ `crucible-mir` (maintained; the SAW 1.5.1 bundle is schema v8). Any issue is handled by coordinated disclosure through
RustCrypto's RUSTSEC/GHSA process (per CLAUDE.md: recorded privately, human-routed, never auto-filed).

Crate layout maps to targets (highest-risk first):
- `hint.rs` (hint encode/decode/use-hint — home of the duplicate-index bug), `verifying.rs`
  (norm + hint checks), `algebra.rs` + `ntt.rs` (the arithmetic, analogous to our v1 work),
  `signing.rs` (`decompose`, home of the timing bug), `sampling.rs`, `encode.rs`.

Phased (multi-month):
- **v2.0 — toolchain spike.** Stand up SAW-Rust: pinned Rust nightly + build `mir-json` matching SAW
  1.5.1's schema (v8); get the crate's `algebra.rs`/`ntt.rs` core to MIR and a first trivial
  `mir_verify`. De-risks the whole effort; this is the gating unknown.
- **v2.1 — spec-conformance of the hint/verify logic.** Model FIPS 204's hint rules (strictly
  increasing indices, `MakeHint`/`UseHint`) and prove `hint.rs`/`verifying.rs` conform. This is where
  a defect of the GHSA genre would surface.
- **v2.2 — arithmetic.** `algebra.rs`/`ntt.rs` reduce + NTT: functional correctness against a Cryptol
  model, plus the overflow/coefficient-bound reasoning (reuse the v1.5 Isabelle machinery; Rust
  release-mode arithmetic wraps, so overflow bugs are possible).
- **Outcomes, honestly:** any issue is routed through coordinated disclosure (RUSTSEC/GHSA); a clean
  result is an independent formal-verification record for the de-facto Rust ML-DSA crate. **Risk:**
  SAW-Rust is more experimental than SAW-C, and RustCrypto's generics/traits can be awkward for MIR;
  budget for tooling friction. Fallback target if Rust fights us: wolfSSL `wolfcrypt/src/dilithium.c`
  (own implementation, deployed in wolfBoot, C = best SAW fit, not independently machine-verified).
- Note: the already heavily-verified targets (`mldsa-native`, Apple corecrypto, OpenSSL/BoringSSL/AWS-LC)
  add little from independent re-verification; v2 deliberately avoids them.

## v3 — constant-time / secret-independence (frontier)
- **Different tool, not this pipeline.** SAW≡Cryptol functional equivalence is not the CT tool; use
  ct-verif / SideTrail-style product programs, Binsec/Rel, or the Jasmin constant-time type system.
- **Different targets.** `montgomery_reduce` is already trivially CT (branch/division/table-free). The
  real CT risk is rejection sampling (`rej_eta`, `poly_uniform*`, challenge gen) and
  `decompose`/`make_hint`/`use_hint` — data-dependent control flow on secret-adjacent values.

## Next targets after fork 1 (shortlist)
A 2026-06 deep-research scan ranked 20 production crypto libraries (secp256k1, rustls-webpki, OpenSSL,
rust-lightning, openCryptoki, tpm2-tss, liboqs, wolfSSL, NSS, Mbed TLS, ...). That list ranks by
deployment / "payment fit" / defect odds. It underweights the one filter that decides feasibility here:
**toolchain fit.** SAW → Cryptol → Isabelle is an *arithmetic-equivalence* tool. It is strong on
bit-exact modular arithmetic (what we proved for ML-DSA) and weak on DER/ASN.1 parsing, stateful
protocol machines, and cert path-validation — where fuzzing/CBMC/Frama-C are the cheaper fit. Filtering
the 20 to "where this exact pipeline has an edge" collapses it to a handful:

- **Tier A (leverage — do first, builds on what exists):** finish the ML-DSA *arithmetic* story beyond
  the NTT (decompose/rounding/packing; partly touched in the v2 Rust audit), or cross to **ML-KEM**
  arithmetic (reduce + NTT). Reuses the Cryptol specs, the wired toolchain, and the v1.5 bound machinery.
  Strongest *paper* ("complete verified ML-DSA arithmetic", not "a 4th unrelated thing") and lowest
  start-up cost. Recommended next, after fork 1 lands and one artifact is published.

  **STARTED 2026-07-14: the ML-KEM cross.** The sequencing gate is met (fork 1 landed:
  `invntt_bridge` mechanized; artifacts published: Zenodo preprint + the Q-SEAL paper under review).
  Target vendored at the same PQClean pin into `target/pqclean-mlkem/` (see `target/README.md`).
  Scope, deliberately one slice: the ML-KEM-512 `clean` reduce layer + forward NTT, C ≡ Cryptol in
  SAW first (16-bit reductions, expected below the SMT wall — itself a boundary datum for paper-1),
  then FIPS 203 transform correctness in Isabelle by reusing the Tier-2 stage-invariant machinery
  (ML-KEM's 7-layer NTT is the same induction stopped one level early, at degree-2 blocks). Not in
  `make verify` until the first proof lands.

  Slice 1 DONE (2026-07-14): reduce layer, `make mlkem-reduce`.
  Slice 2 DONE (2026-07-16): forward NTT C ≡ Cryptol. `make mlkem-ntt` proves
  `PQCLEAN_MLKEM512_CLEAN_ntt(a[256])` ≡ Cryptol `ntt` (7 Cooley-Tukey levels), on the -fwrapv
  bitcode with montgomery_reduce as an uninterpreted override, ~3.5 s, in `saw.yml`. Two solver
  datums for the paper: (a) the equality discharges under SBV `unint_z3` but the what4 `w4_unint_z3`
  backend does not terminate within 9 min on it, the reverse of the reduce layer where z3 worked and
  cvc5 stalled; (b) unlike ML-DSA, the int16 butterfly cannot overflow int, so the C is UB-free with
  no coefficient bound, but the ~2700 nsw side conditions on the default bitcode do not discharge as
  one monolithic goal (either backend), so -fwrapv is still used for the equivalence (see
  ASSUMPTIONS).

  Slice 3 STARTED (2026-07-16): FIPS 203 forward-transform correctness in Isabelle. Foundation
  landed (`spec/isabelle/kem/`, session `Kem_Base` builds green, 0 sorry): the forward model
  `model/cryptol/MLKEM_NTT.cry` lifts via cryptol-to-isabelle to `MLKEM_NTT.thy` on the AFP
  `Number_Theoretic_Transform` + `Cryptol` base. The math differs from the ML-DSA Tier-2: mod 3329
  has a 256th root of unity but no 512th, so X^256+1 splits only into 128 degree-2 factors. The
  target theorem is the INCOMPLETE transform: for i<128, the output pair (f_hat[2i], f_hat[2i+1]) is
  the residue of f mod (X^2 - zeta^(2*brv7(i)+1)), i.e. f_hat[2i] = sum_j f[2j]*g^j and
  f_hat[2i+1] = sum_j f[2j+1]*g^j mod q with g = zeta^(2*brv7(i)+1), zeta=17. Remaining bricks
  (multi-session, mirrors the ML-DSA Tier-2 shape): (a) a normal-domain reference twin of the model
  + a montgomery bridge (the zetas table and fqmul are montgomery-domain, as in ML-DSA Mont_Bridge);
  (b) the 7-layer Cooley-Tukey routing == the even/odd length-128 sub-transforms (the incomplete-split
  analogue of the ML-DSA CT_Routing/Negacyclic_Bridge, NOT a direct reuse); (c) the degree-2 residue
  characterization as the spec, chained onto AFP length-128 NTT facts. All three bricks have since
  landed hole-free; Kem_Work is now gated in `make verify` (see the 2026-07-23 progress entry below).
  Progress (2026-07-17): brick (a) COMPLETE. `Kyber_Mont.thy` (Kem_Base builds green, 0 sorry),
  theorem `montgomery_reduce_correct_kem`: for -2^15*q <= sint_seq a < 2^15*q, the lifted ML-KEM
  `montgomery_reduce` satisfies 2^16 * sint_seq(result) == sint_seq a (mod q=3329) and strict
  -q < result < q. Full chain, mirroring ML-DSA end to end: `mont_core_kem` (integer core:
  T==A*QINV(mod 2^16) + int16/range bounds => r=(A-T*q)div 2^16 correct) -> `red_value_kem` +
  `tcong_kem` (word layer, QINV = -3327 = 62209 mod 2^16, no int32 overflow) -> `bval_kem` +
  `probe_sext32` (seq->word lowering of the lifted def) -> assembled. Stated over sint_seq (the
  signed reading of the bits SAW checks C against), as the ML-DSA montgomery_reduce_correct;
  the model's si16/si32-wrapped mont_correct predicate is the same value, linking si16==sint_seq
  is a deferred cosmetic bridge (not a correctness gap).
  Progress (2026-07-18): brick (b) routing seams landed (Kem_Work session, `work/Kyber_Route.thy`,
  builds green on the Kem_Base heap, 0 sorry). Three reusable facts the 7-level routing consumes:
  `ntt_unfold` (the model foldl over level indices 0..6 == the explicit 7-fold nttLevel
  composition, via foldl_seq.rep_eq); `sint_add16`/`sint_sub16` (int16 +/- compute integer +/-
  when the true result stays in [-2^15, 2^15), the no-overflow seam for the butterfly's
  unreduced adds); `butterfly_law_kem` (packages the foundation lemmas: for any table index k and
  coeff |x| <= B <= 32767, fqmul zetas[k] x is a correct normal-domain product, -q < it < q and
  2^16*it == zetas[k]*x mod q). This mirrors Bridge_Word's op_add/red_mul/red_sub seams, which
  landed before the full per-layer laws. Next: the per-level coefficient laws (nttLevel i output
  == abstract butterfly on sint coeffs), the ML-KEM analogue of layer1_coeff. Level 0 (len=128,
  twolen=256, base=1, twiddle zetas[1]) matches ML-DSA layer1; needs the [16]-word index unfold
  (map_seq_nth on seq_compr + word-indexed @ access, m mod 256 < 128 test, m+/-128), then chain
  the 7 levels with a magnitude-bound invariant (|coeff| grows <= q per level, stays < 2^15).
  Then brick (c) degree-2 residue spec.
  Progress (2026-07-19): index helpers for the per-level unfold landed (Kem_Work green, 0 sorry):
  `to_nat_from_nat16`/`pos_nat_from_nat16` recover the nat index from the [16] word for the model's
  `a @ m = nth_seq a (pos_nat m)` access, the ML-KEM analogue of ML-DSA `idx_val` at 16-bit width
  (same word_seq_convs + unat_of_nat route, minus the zext). Next: the remaining index helpers
  (div 256 = 0 for the twiddle index, the `m mod 256 < 128` half-test, `pos_nat (m +/- 128)`), then
  assemble level0_lo/hi (nttLevel 0 access == a[n] +/- fqmul(zetas[1], a[n+/-128])) as one apply-script
  mirroring Bridge_Word.layer1_lo/hi.
  Progress (2026-07-19, cont.): level-0 coefficient law COMPLETE (Kem_Work green, 0 sorry). The full
  index-helper set landed (to_nat_plus128/minus128, to_nat_zidx_lo0/hi0, half_test0, all via the
  word_seq_convs + unat route), then `level0_lo`/`level0_hi` assembled and combined into
  `level0_coeff`: for n<256, nttLevel 0 a at n = (n<128 ? a[n] + fqmul(zetas[1], a[n+128]) :
  a[n-128] - fqmul(zetas[1], a[n])). Word-exact, the ML-KEM analogue of Bridge_Word.layer1_coeff.
  Next: levels 1..6 (same recipe, different len/twolen/base and twiddle index range: level i has
  len=128>>i, base=2^i, and the twiddle spans base..base+2^i-1, so the zetas index is no longer the
  constant 1), then chain via a magnitude-bound invariant into the sint recurrence. Then brick (c).
  Progress (2026-07-20): level-1 coefficient law LANDED (Kem_Work green, clean rebuild, 0 sorry).
  Both level-1 blockers cracked:
  (1) Shift reduction. The level constants are seq shifts (`len = 0x80 >> i`, `twolen = 0x100 >> i`,
  `base = 0x1 << i`) which the level-0 narrow simp did not evaluate for i>=1. The Cryptol backtick
  form `>>`{16,[16],Bit}` does not parse in a lemma prop, and the `right_shift_op` form does not
  match the goal (simp normalizes the shift amount `to_int (1::[16])` to `bl_to_bin(seq_to_list 1)`
  before the rewrite can fire). Fix: two-part, all `by eval`, fed into the SAME narrow first simp
  (no broad `cryptol_prim_defs`/`word_seq_convs`): `amt1: bl_to_bin (seq_to_list (1::[16])) = 1`
  collapses the normalized shift amount to the literal `1`, then `right_shift (0x80::[16]) 1 = 0x40`
  / `right_shift (0x100::[16]) 1 = 0x80` / `left_shift (0x1::[16]) 1 = 0x2` reduce the constants.
  For levels i=2..6 the analogue is `bl_to_bin (seq_to_list (i::[16])) = i` plus the three literal
  shift reductions at that i (values: len=128>>i, twolen=256>>i, base=2^i).
  (2) presburger hang avoided by construction: no `n+64<256` partner bound (both legs stay
  `nth_list`, match un-reduced), upper-leg twiddle stated literally as `2 + (n-64) div 128`.
  Landed: to_nat_plus64/minus64, to_nat_zidx1_lo/hi, half_test1, level1_lo/hi, level1_coeff (for
  n<256, nttLevel 1 a at n = n mod 128<64 ? a[n] + fqmul(zetas[2 + n div 128], a[n+64]) :
  a[n-64] - fqmul(zetas[2 + (n-64) div 128], a[n])). Next: levels 2..6 by the same recipe, then
  chain the 7 levels via the magnitude-bound invariant into the sint recurrence. Then brick (c).
  Progress (2026-07-20, cont.): levels 2..6 coefficient laws LANDED (Kem_Work green, 0 sorry), same
  recipe as level 1 with the per-i shift reductions (len=128>>i, twolen=256>>i, base=2^i) and the
  widening twiddle span (zetas index base..base+2^i-1). The 7 levels chain through a per-level
  magnitude-bound + congruence invariant (generic machinery: |coeff| grows <= q per level, stays
  < 2^15) into the sint recurrence `ntt_recurrence` (the montgomery model `ntt` at output k equals
  `applyNK 7 (sfk w) k` mod q on a reduced input). Brick (b) done.
  Progress (2026-07-22..23): brick (c) COMPLETE, and the whole ML-KEM forward chain is now CI-gated.
  `work/Kyber_Residue.thy` (session Kem_Work, 0 sorry/oops) proves the closed-form stage invariant
  (`inv_formK` lower/upper-leg recursion + `applyNK_inv` induction, twiddle bit-reversal reduction)
  and composes it with `ntt_recurrence` into the final theorem `ntt_residue`: for a reduced input
  (`boundedK 3328 w`) and k < 256,

      sint_seq (ntt w ! k) mod 3329
        = (SUM m<128. sfk w (k mod 2 + m*2) * 17^((2*brv7 (k div 2) + 1)*m)) mod 3329

  i.e. output position k = 2i+c is the even (c=0) / odd (c=1) coefficient of the FIPS-203 degree-2
  residue f mod (X^2 - 17^(2*brv7(i)+1)); `ntt` is the montgomery-domain model SAW checks the C
  against. That is the FIPS-203 forward NTT for Kyber's incomplete split. Verified in-session
  2026-07-23 (`isabelle build -d spec/isabelle/kem -v Kem_Work` -> `Finished Kem_Base` +
  `Finished Kem_Work`, exit 0; re-runs and fails on an injected false lemma, so the gate is not
  vacuous). Wired into `make verify` via the new `mlkem-isabelle` target (was excluded); the
  no-sorry grep in verify.yml already covers spec/isabelle/kem. The C == Cryptol legs (mlkem-reduce,
  mlkem-ntt) stay gated on every push in saw.yml. Also confirmed the brick-(a) "si16 == sint_seq
  deferred cosmetic bridge" is genuinely cosmetic, not a seam: the whole chain
  (montgomery_reduce_correct_kem, butterfly_law_kem, ntt_residue) is stated over sint_seq, the signed
  reading of the exact bits SAW checks; si16 is only an internal model alt-predicate of equal value.
  Scope, stated plainly at the time: this was FORWARD NTT + reduce ONLY for ML-KEM (contrast
  ML-DSA, which has forward + inverse); see the 2026-08-11 entry below for the inverse leg since
  started. Overflow-freedom needs no coefficient-bound induction here: the int16 butterfly cannot
  overflow int32, so the C is UB-free with no coefficient bound (see ASSUMPTIONS, ML-KEM forward
  NTT slice 2).

  ML-KEM inverse NTT, C ≡ Cryptol leg DONE (2026-08-11): `invnttLevel`/`invntt` added to
  `model/cryptol/MLKEM_NTT.cry` (7 Gentleman-Sande levels, zeta indices derived closed-form as
  `zetas[top - b]` with `base = 1 << (6-ell)`, `top = 2*base-1`, cross-checked against a literal
  transliteration of the C's `k`-counter loop in Python before trusting the closed form; final
  `f = 1441` scale). Simpler than ML-DSA's inverse: the C re-reduces the low leg every level
  (`barrett_reduce(t + r[j+len])`) instead of leaving it to double, so there is no per-level
  growth to bound. Round-trip `invntt(ntt(x)) == MONT*x mod q` checked in Cryptol (`:check
  roundtrip`, 2000/2000 on barrett-reduced input; an earlier unconstrained-input version of the
  property threw a false counterexample by feeding `fqmul` outside `montgomery_reduce`'s
  documented precondition, a test-domain bug not a model bug, caught by cross-checking against the
  Python transliteration). `proof/saw/mlkem_ntt.saw` extended: `PQCLEAN_MLKEM512_CLEAN_invntt` ==
  Cryptol `invntt` on the -fwrapv bitcode, montgomery_reduce + barrett_reduce as uninterpreted
  overrides (`unint_z3`), plus an inline result[0]+1 non-vacuity mutant (the forward proof's claim
  of `mutation-test` coverage was FALSE for ML-KEM -- that script only mutates ML-DSA's
  montgomery_reduce; the forward proof now has its own inline result[0]+1 mutant too, fixed
  2026-08-14, so both directions have real coverage). `make mlkem-ntt` exits 0.

  Isabelle lift regenerated (2026-08-11, mechanical, cryptol-to-isabelle) to include
  `invf`/`invnttLevel`/`invntt`/`roundtrip`; `Kem_Base` and `Kem_Work` both re-verified green on
  top of it unchanged.

  `barrett_reduce_correct_kem` PROVEN in Isabelle (2026-08-11, `spec/isabelle/kem/Kyber_Barrett.thy`,
  new file in the `Kem_Base` session): for every int16 input, the lifted `barrett_reduce` is a
  correct round-to-nearest Barrett reduction (centered representative mod q, `-1664 <= r <= 1664`).
  The bound is checked by `eval` over the full 65536-value domain rather than an algebraic interval
  derivation -- cheaper and more robust than hand bounds at this size. Non-vacuity spot-checked by
  hand (a wrong bound was confirmed to fail the build, then reverted). This clears the arithmetic
  prerequisite invntt's low leg needs (it re-reduces through barrett_reduce every level, unlike
  montgomery_reduce which the forward proof already covered).

  NEXT, and the real remaining work: the CRT-recombination brick -- Isabelle FIPS-203 inverse
  correctness, mirroring brick (b)+(c) of the forward leg (`Kyber_Route.thy`/`Kyber_Residue.thy`)
  but for the Gentleman-Sande direction. That took about a week of iterative proof engineering the
  first time (2026-07-18 to 2026-07-23); expect comparable effort here, not a quick follow-on. Also
  open: the overflow/no-UB argument stated explicitly for the inverse (expected short, no induction
  needed, barrett_reduce caps magnitude every level) and gating the inverse in `make verify`.
- **Tier B (greenfield, deliberate new domain):** **bitcoin-core/secp256k1 field reduction** (the
  5×52 / 10×26 limb reduce — same shape as our Montgomery/Barrett work). Best *external* story
  (wallet/Bitcoin money, name recognition) and clean methodological transfer. Caveat: novelty is
  narrower than the doc implies (safegcd inverse and a scalarmult subset already have public proofs),
  so scope the first slice to field reduction, not the whole signing path. **curve25519-dalek**
  non-fiat backends are a secondary Tier-B option.
- **Avoid for this pipeline (despite high doc ranks):** rustls-webpki cert validation, openCryptoki
  PKCS#11 templates, tpm2-tss marshalling, GnuTLS/OpenSSL X.509/CMS. Parser/state-machine heavy; you'd
  fight the toolchain, and the defects there are parsing bugs fuzzing finds more cheaply.

Effort reality-check: the doc's "L = 2–4 months for one researcher" is optimistic for the full
SAW→Isabelle pipeline. The ML-DSA forward NTT alone was weeks of grind for one subroutine, and the
inverse is still in progress. Scope first slices to a single arithmetic kernel, not a library.

**Sequencing rule (hard-learned):** do not start a new target until fork 1 lands AND one credible
artifact is published. The ePrint rejections (3×) came from shipping proof work without a landed
publication; broadening targets before fixing that just repeats the pattern. Leverage beats greenfield
until there is one external win on the board.

## v4 — the convolution theorem: prove the NTT actually multiplies (SCOPED 2026-09-20)

Everything proven so far says the transform *is* the transform (`fwd_ntt_correct`,
`ntt_signed_correct`), that the inverse *is* the inverse (`inv_ntt_correct`,
`invntt_signed_correct`), and that the two round-trip (`INNTT_NNTT`, `NNTT_INNTT`, both `n·id`).
None of it says the NTT *multiplies*. There is no pointwise multiplication anywhere in the tree: no
Cryptol function, no SAW spec, no Isabelle theorem, and `poly.c` is not vendored.

That is the structural gap. The NTT exists in ML-DSA for one reason, to compute products in
`R_q = Z_q[X]/(X^256+1)` in `O(n log n)`, and the theorem that justifies it is

    invntt(ntt f ⊙ ntt g) = f ⋆ g     in R_q

Until that lands, every result here is about a transform in isolation rather than about an operation
ML-DSA performs. Both external rejections so far (VSTTE, and the AFP editor's "very partial") read as
reactions to exactly that. This is also the one place where a single theorem converts the existing
pile into a structure, which is why it goes before any new target.

**Prior art, corrected 2026-09-26 after a review found it.** The `Number_Theoretic_Transform` entry
we depend on has no convolution theorem, which is what the earlier version of this paragraph said.
That was true and misleading: the AFP `CRYSTALS-Kyber` entry proves the stronger statement.
`NTT_Scheme.thy:466,737,1043` give `mult_negacycl`, `ntt_mult` and

    convolution_thm_ntt_poly:  f*g = inv_ntt_poly (qr_mult_coeffs (ntt_poly f) (ntt_poly g))

over the quotient type `'a qr` (`Kyber_spec.thy:178`), so there `f*g` is ring multiplication rather
than an index formula, and there is no residual factor of `n` because the locale carries `ninv`.
`module_spec` (`Kyber_spec.thy:359`) is generic in q and n and assumes exactly `n = 2^n'`,
`prime q`, `qr_poly' = X^n + 1`, which ML-DSA satisfies. Our `Negacyclic_Conv` is the coordinate
shadow of a theorem that already exists.

What is genuinely ours and not in that entry: `psi_pow_n` derives `psi^n = -1` from the minimality
of `ord omega`, where `NTT_Scheme.thy:28` assumes it; and `w_order_minimal` pins the order from two
facts where `Powers3844.thy:13` checks 255 powers with `by eval`. Both are small strengthenings of
an existing AFP entry, which is a patch, not a new entry.

That `negconv` is multiplication in `R_q` was missing until 2026-10-04 and is now proven:
`negconv_is_mult` (`spec/isabelle/tier2/inv/Negacyclic_Poly.thy`, `Tier2_Inv`, no `sorry`/`oops`,
and `Thm_Deps.all_oracles` reports no oracle) states
`Poly (negconv xs ys) = (Poly xs * Poly ys) mod (monom 1 n + 1)` for lists of length `n`. The proof
is `conv_row`'s rearrangement run at `X` with monomials: the wrap-around terms give
`X^(a+n) = (X^n + 1) X^a - X^a`, the `(X^n + 1)` parts are collected into an explicit quotient, and
`degree (Poly (negconv xs ys)) < n` pins `negconv` as the remainder. This is a known fact (the AFP
`CRYSTALS-Kyber` entry has it generically); it is re-proved here to connect it to our `negconv`.

### Where it goes

`negacyclic_butterfly` (`spec/isabelle/tier2/Negacyclic_NTT.thy`), the locale that already hosts
`NNTT_eq_FNTT_twist`. The key reading: `nntt xs kk = (∑ j<n. xs!j * ψ^((2kk+1)*j))` is evaluation of
the coefficient list at `ψ^(2kk+1)`, so `NNTT` is the CRT map onto the n roots of `X^n + 1` and the
convolution theorem is the statement that evaluation is a ring homomorphism.

### Proof obligations

- **O1 `psi_pow_n`: `ψ^n = -1`.** Needed for every evaluation point to be a root of `X^n+1`, and not
  currently derivable in plain `negacyclic`, which assumes only `psi_sq: ψ*ψ = ω`. It *is* derivable
  in `negacyclic_butterfly`: `ψ^(2n) = ω^n = 1` so `(ψ^n)^2 = 1`, and over `prime_card mod_ring` that
  forces `ψ^n = ±1`; if `ψ^n = 1` then `ω^(n div 2) = 1` with `0 < n div 2 < n`, contradicting the
  minimality in `omega_properties`. `n` is even from `n_two_pot` plus `n_lst2`. Small.
  Checked numerically for the ML-DSA instance: ψ = 1753 has order exactly 512 mod q and
  `1753^256 = 8380416 = -1`.
- **O2 `negconv`.** Define negacyclic convolution on coefficient lists: coefficient k of `f*g` minus
  coefficient `k+n`, the wrap-around picking up the sign from `X^n = -1`. Definitional.
- **O3 `nntt_eval`.** `nntt xs kk = eval xs (ψ^(2kk+1))` for an `eval xs z = (∑ j<n. xs!j * z^j)`.
  Unfolding only.
- **O4 `eval_point_is_root`.** `(ψ^(2kk+1))^n = -1`, since `2kk+1` is odd and O1. Small.
- **O5 `NNTT_mult` (the substantive one).** `length xs = n ⟹ length ys = n ⟹
  NNTT (negconv xs ys) = map2 (*) (NNTT xs) (NNTT ys)`. Pointwise at each `kk`: the unreduced product
  has `2n-1` coefficients, and at a point with `z^n = -1` the high half satisfies `z^(k+n) = -z^k`,
  so evaluation commutes with reduction mod `X^n+1`. A finite double-sum rearrangement; this is where
  the work is.
- **O6 `conv_via_NNTT`.** `INNTT (map2 (*) (NNTT xs) (NNTT ys)) = map ((*) (of_int_mod_ring n)) (negconv xs ys)`.
  Immediate from O5 and the existing `INNTT_NNTT`.

### Status (2026-09-23)

O1-O6 are **proven** in `spec/isabelle/tier2/inv/Negacyclic_Conv.thy`, session `Tier2_Inv`, build
exit 0, no `sorry`/`oops`/`smt`/`by eval`. The theorems are `psi_pow_n` (O1), `nntt_negconv` (O5),
`NNTT_negconv` and `negconv_via_NNTT` (O6). O1 needed no new locale assumption, as scoped.

The `negconv` definition was checked against an independent long-division implementation of
multiply-then-reduce-mod-(X^n+1) at (n,q) = (2,17), (4,17), (8,97), (16,3329) and (256, 8380417),
0 mismatches, and `nntt_negconv` was checked numerically at the ML-DSA parameters across all 256
indices. That is a check on the definition, not a proof, and it is there because Isabelle proves
theorems about the definition we wrote.

- **O9 (non-vacuity). CLOSED 2026-09-24.** `mldsa_model`
  (`spec/isabelle/tier2/inv/Mldsa_Instance.thy`) proves
  `negacyclic_butterfly 8380417 256 32736 w mu ps 8`, a closed proposition with no premises, so the
  locale is inhabited at the parameters ML-DSA uses. Everything in `Negacyclic_Conv` is therefore
  non-vacuous, and so are the pre-existing `INNTT_NNTT` / `NNTT_INNTT`, which had the same gap.
  `Tier2_Inv` exits 0 with no `sorry`/`oops`/`smt`/`by eval`, and is now gated: `make convolution`,
  in `make verify`.

  Two mutation controls, because a model theorem that cannot fail would say nothing. Changing
  `psi` from 1753 to 1754 breaks the chain at `ps_sq`, which tests the chain but not the model
  itself, since psi is hardcoded in that lemma's statement. Changing `k` from 32736 to 32737
  isolates the model: `k` occurs in no intermediate lemma, only in the `p = k*n + 1` obligation, and
  the proof then fails inside `mldsa_model` with goal `False`. So that obligation is load-bearing.

  Stated as the locale predicate rather than an `interpretation`, for a reason this entry first got
  wrong. It is **not** the `negacyclic`/`butterfly` diamond: interpreting `ntt` alone, with no
  diamond, fails identically. The cause is a name clash inside the AFP entry, where
  `Preliminary_Lemmas.thy:339,348` prove lemmas `omega_properties`/`mu_properties` in `preliminary`
  and `NTT.thy:16,17` name `ntt`'s assumptions the same. On interpretation both must be noted under
  one qualified name and Isabelle refuses, so a **global** `interpretation` in a fresh theory
  fails. Scope corrected 2026-09-28: in-context `interpretation` works, and AFP `CRYSTALS-Kyber`
  uses exactly that at `NTT_Scheme.thy:176`, so an earlier claim here that the entry could not be
  interpreted at all was wrong. Usability bug, reported upstream. Proof-local `interpret` works, and the
  instantiated theorems are now exported via `[OF mldsa_model]` as `mldsa_NNTT_negconv` and
  `mldsa_negconv_via_NNTT`.

  The order argument came out as scoped. `w_order_minimal` proves `w^m = 1 and m != 0 ==> m >= 256`
  from two facts rather than the 255 power checks the AFP Kyber entry does by eval: the exponents
  killing `w` are closed under remainder against 256, so a counterexample below 256 would divide
  256 = 2^8 and therefore divide 128, making `w^128 = 1` against `w^128 = -1`.

- **O9, earlier status (superseded).** Ingredients proven in
  `spec/isabelle/tier2/inv/Mldsa_Instance.thy` (`Tier2_Inv`, exit 0, no holes): the type
  `fin8380417` with its `finite` / `nontriv` / `prime_card` instances, primality via Pratt rather
  than the `by eval` oracle the AFP Kyber entry uses, the eight-step squaring chain giving
  `w^256 = 1` and `w^128 = -1`, plus `mu * w = 1`, `ps * ps = w` and `w != 1`. Still to do: the
  order-minimality lemma (`w^m = 1 and m != 0 ==> m >= 256`, which needs that the exponents killing
  `w` are closed under subtraction, hence contain `gcd(m,256)`, which divides 128 and contradicts
  `w^128 = -1`) and the `interpretation` itself. Until those land O9 is NOT closed.

  Two tactic notes worth keeping, both cost an hour each to find. `metis` on the numeral-carrying
  chain goals ran 3444 s per goal without closing; the chain needs explicit calculational steps.
  And `prime CARD(fin8380417)` must go to `blast` against the Pratt result, never to `simp`, which
  tries to decide primality of a 7-digit numeral by trial division and does not return.

- **O9, the original statement.** All of O1-O6 live in `negacyclic_butterfly`, and
  **nothing exhibits a model of that locale**: there is no `interpretation` of `ntt`, `butterfly`,
  `negacyclic` or `negacyclic_butterfly` at concrete parameters anywhere in this development or in
  the AFP entry it depends on. A theorem proven in an uninhabited locale is vacuous, so until this
  is discharged the convolution results are conditional. The witness is `CARD('a) = 8380417`,
  `n = 256`, `N = 8`, `k = 32736`, `omega = 3073009`, `psi = 1753`; the work is building a numeral
  type of cardinality 8380417 and checking the order conditions. This also applies retroactively to
  `INNTT_NNTT` and `NNTT_INNTT`, which have the same gap, and it is why `Tier2_Inv` is not in
  `make verify`.

### Bridge to the implementation

- **O7 (SAW). DONE 2026-09-26.** `poly.c` vendored at the pin with its header closure
  (`rounding.h`, `symmetric.h`, `fips202.h`, declarations only), SHA-256 pinned in
  `check_target_identity.sh`, and `PQCLEAN_MLDSA44_CLEAN_poly_pointwise_montgomery` verified equal
  to the Cryptol `pointwise` on the `-fwrapv` module with `montgomery_reduce` as the proven
  uninterpreted override, plus a rejected result[0]+1 mutant. `saw proof/saw/mldsa_ntt.saw` exits 0.
  Scope recorded as A-POINTWISE: the three `struct.poly` arguments are disjoint allocations, so the
  aliasing case the reference uses is not covered.
- **O8 (the scale factor). DONE 2026-10-04.** `poly_pointwise_montgomery` leaves `x*R^-1`, and
  `invntt_tomont`'s tail applies `f*R^-1` with `f = 41978 = mont^2/256` (`ntt.c:80`). Together with
  the factor `n` from the unnormalised inverse these compose to exactly 1, and that is now proven
  rather than checked numerically. Theorem `ntt_mult_correct`
  (`spec/isabelle/tier2/convwork/Conv_Bridge.thy`, session `Tier2_Conv`, build exit 0, no
  `sorry`/`oops`/`smt` anywhere in its dependencies). It does depend on the code-generator oracle:
  `Thm_Deps.all_oracles` reports `Code_Generator.holds_by_evaluation` for `ntt_mult_correct` and
  `ntt_mult_ring`, inherited through `ntt_signed_correct`, `invntt_signed_correct` and
  `ntt_out_bounded` from the `by eval` facts about the twiddle tables (they tie the C `zetas` table to
  powers of 1753, so they matter to this result). The new theories themselves contain no `by eval`,
  and `negconv_is_mult`, `conv_int` and `negconv_int_ring` are oracle-free. Statement:

      ntt_bounded 8380416 a ==> ntt_bounded 8380416 b ==> k < 256 ==>
        sint_seq (nth_seq (invntt (pointwise (ntt a) (ntt b))) k) mod 8380417
          = negconv_int (sf a) (sf b) k mod 8380417

  `ntt`, `pointwise` and `invntt` are the lifted Cryptol models SAW checks `ntt`,
  `poly_pointwise_montgomery` and `invntt_tomont` against. The hypothesis is the centered window
  `|coeff| < q` on both inputs. The intermediate bounds are derived, not assumed: forward outputs
  stay within `75423752` (9q, unreduced), so the pointwise products stay inside the montgomery
  precondition (`75423752^2 < 2^31 q`), and the pointwise outputs land back inside `|coeff| < q`,
  which is what `invntt_signed_correct` needs. The ring side is `conv_int`
  (`spec/isabelle/tier2/inv/Conv_Ring.thy`, in `Tier2_Inv`): `negconv_via_NNTT` instantiated at
  `mldsa_model` and converted to integers, so the conclusion mentions no locale constant.
  Cancellation uses `41978 * 256 == 2^64` and `7593442 * 2^64 == 1 (mod q)`.

  `ntt_mult_ring` (same file) composes this with `negconv_is_mult` through `negconv_int_ring`
  (`Conv_Ring.thy`): the output coefficients, as a polynomial over `Z_q` (type
  `fin8380417 mod_ring poly`), equal `(Poly a * Poly b) mod (X^256 + 1)`, with `Poly`, `*` and `mod`
  from HOL-Library.

  Mutation evidence, stated for what it is worth. Flipping the sign of the wrap-around term in
  `negconv_int` breaks a substantive step (`Conv_Ring.thy`, the goal left is `of_int (f x) = 0`), so
  that definition is load-bearing. The other edits tried (a factor 2 in the conclusion of
  `ntt_mult_correct`, `X^n - 1` in `negconv_is_mult`, `X^128 + 1` in `ntt_mult_ring`) are rejected,
  but only because the proof script stops matching the edited statement: an audit showed the script
  rejects a true, equivalent edit in the same way. Those three are not refutations and are not
  counted as evidence. None of these runs is scripted or gated.

  Where ML-DSA uses this composition (checked against `sign.c` / `polyvec.c` at the pin `202a8f9`;
  `polyvec.c` has since been vendored, `sign.c` has not). Covered: the signer's `c*s1`, `c*s2` and `c*t0`, where both operands are
  raw `ntt` outputs of centered inputs and the output does not alias an input. Not covered: keygen's
  `A*s1` and the signer's `A*y` (A is sampled directly in NTT form, so it is not an `ntt` output, and
  the four products are summed and passed through `reduce32` before `invntt_tomont`), and
  verification's `invntt(A*z - c*(t1 << 13))` (subtraction and reduction sit between pointwise and
  inverse, and the pointwise call there aliases its output with the second operand). Covering these
  needs a linearity/accumulation lemma for an arbitrary NTT-domain operand with `|coeff| < q`, plus
  the `reduce32` step.

  What this does not cover. (1) The call sites above. (2) The C link is three separate SAW
  equivalences on the `-O0 -fwrapv` bitcode. The `-fwrapv` to standard-C step is mechanized for the
  forward NTT on its input window (`ntt_nsw.saw`, see ASSUMPTIONS) and argued, not mechanized, for
  the inverse. (3) A-POINTWISE: the aliasing form verification uses was added later (see below). (4) Inputs outside `|coeff| < q`.

- **A*y, and the loops around it. DONE 2026-10-04.** The matrix products in keygen (`A*s1`) and
  signing (`A*y`) are not `ntt` outputs times `ntt` outputs: A is sampled directly in NTT form, and
  each row is four pointwise products summed with `poly_add`, then `poly_reduce`, then
  `invntt_tomont`.

  C side (`make saw`, exit 0). Each obligation below has a mutant (the claimed postcondition with 1
  added to coefficient 0) that SAW refutes with a counterexample at the postcondition.
  - Per polynomial: `poly_add` in the aliasing form `c == a` the accumulator uses, `reduce32` on the
    `-fwrapv` module for all inputs, `poly_reduce`, `polyvecl_pointwise_acc_montgomery` (L = 4),
    and the one-line wrappers `poly_ntt` and `poly_invntt_tomont`. New Cryptol models `padd`,
    `preduce`, `acc` in `model/cryptol/MLDSA_NTT.cry`.
  - Loops: `polyvec_matrix_pointwise_montgomery` (K = 4 rows of `acc`), `polyvecl_ntt`,
    `polyveck_ntt`, `polyvecl_invntt_tomont`, `polyveck_invntt_tomont`, `polyveck_reduce`, and
    `polyvecl/polyveck_pointwise_poly_montgomery` (the `c*s1`, `c*s2`, `c*t0` loops, non-aliasing as
    the signer calls them). Models are Cryptol comprehensions over the lifted per-polynomial
    functions, so the per-polynomial Isabelle theorems apply entry by entry.
  These SAW proofs use the already-proven callee specs as overrides with the callee uninterpreted,
  so they establish routing: call order, which entry goes where, aliasing, and that inputs are left
  unchanged. The arithmetic content is on the Isabelle side. `polyvec.c`/`polyvec.h` were vendored at
  the pin for this (`target/README.md`).

  Isabelle side (`spec/isabelle/tier2/accwork/Acc_Bridge.thy`, session `Tier2_Acc`, exit 0):
  - `acc_mult_fips`: for NTT-domain rows `u` and `v` with every coefficient within 9q,
    `256 * invntt(preduce(acc u v))_k == sum_i sum_m u_i[m] * v_i[m] * zeta^(-(2 brv(m) + 1) k)`
    mod q, FIPS 204's unnormalised `NTT^-1(sum_i A_hat_i o y_hat_i)`.
  - `acc_mult_ring`: for rows `u` within 9q, `v_i = ntt(y_i)` with `|y_i coeff| < q`, and every
    choice of integer polynomials `f_i` whose transforms are the rows of `u` mod q, the output as a
    polynomial over `Z_q` equals `(sum_i f_i * y_i) mod (X^256 + 1)`. `acc_mult_ring_ex` shows such
    `f_i` always exist (`ntt_int_surj`: the transform is onto mod q).
  Bounds are derived: each product is below q, the four-term sum is below 4q (no int32 wrap in
  `poly_add`), that meets `reduce32`'s precondition, and `reduce32`'s output window meets the
  inverse transform's. The A bound is 9q, which holds for any 23-bit value; `poly_uniform` masks to
  23 bits.

  Oracles, gated: an ML block at the end of `Acc_Bridge.thy` makes the build fail unless
  `acc_mult_ring`, `acc_mult_fips`, `ntt_mult_ring` and `ntt_mult_correct` depend on exactly
  `Code_Generator.holds_by_evaluation` (inherited from the twiddle-table facts) and on no proof hole,
  and `acc_exact`, `ntt_int_surj`, `negconv_sum_ring`, `negconv_int_ring`, `conv_int` and
  `negconv_is_mult` on no oracle. Flipping one expectation makes the build fail with the measured set.

  Mutation on the Isabelle side: none scripted. An unscripted check by the reviewer replaced the last
  term of `acc` with `pointwise (u@3) (v@2)`; the build then fails at one command, the closing step
  of `acc_exact`. That shows the definition is used; it is a broken proof, not a refuted statement.

  Scope. (1) The order in which `sign.c` calls these functions is read from `sign.c`, which is not
  vendored, not proven. (2) ML-DSA-44 only (L = K = 4 in the models). (3) The 9q bound on A is read
  from `poly_uniform`'s 23-bit mask, not proven. (4) The `-fwrapv` to standard-C step for `poly_add`,
  the accumulator and the inverse NTT is argued from the derived bounds, not mechanized. See A-ROW
  in ASSUMPTIONS. (Superseded 2026-10-11 for `poly_add` and the accumulator: see "No overflow on a
  normal build" below. The inverse NTT stays argued.)

  With that scope: every polynomial multiplication in keygen and signing at the pin (`A*s1`, `A*y`,
  `c*s1`, `c*s2`, `c*t0`) runs through functions verified here, down to the loops `sign.c` calls.

- **Verification's `A*z - c*t1*2^d`. DONE 2026-10-09.** FIPS 204 Alg 8 computes
  `w1' = NTT^-1(A_hat o NTT(z) - NTT(c) o NTT(t1 * 2^d))`. The reference does it as the matrix loop,
  then `polyveck_shiftl(t1)`, `polyveck_ntt(t1)`, `polyveck_pointwise_poly_montgomery(t1, cp, t1)`
  (output aliasing the vector operand), `polyveck_sub(w1, w1, t1)` (output aliasing the first
  operand), `polyveck_reduce`, `polyveck_invntt_tomont`.

  C side (`make saw`, exit 0, each with a perturbed-postcondition mutant refuted by a counterexample):
  `poly_pointwise_montgomery` with `c == b`, `poly_sub` with `c == a`, `poly_shiftl`, and the loops
  `polyveck_shiftl`, `polyveck_sub` (`w == u`) and `polyveck_pointwise_poly_montgomery` (`r == v`).
  New Cryptol models `psub`, `pshiftl` (definitions added, none changed; lift regenerated).

  Isabelle side (`spec/isabelle/tier2/verwork/Ver_Bridge.thy`, session `Tier2_Ver`, exit 0):
  - `ver_row_fips`: for NTT-domain rows within 9q,
    `256 * invntt(preduce(psub(acc u v, pointwise ch th)))_k` equals the closed-form unnormalised
    inverse transform of `sum_i u_i o v_i - ch o th`, mod q. That closed form is FIPS 204's
    `NTT^-1` (times 256) through the earlier `inv_ntt_correct`.
  - `ver_row_ring`: with `v_i = ntt(z_i)`, `ch = ntt(c)`, `th = ntt(pshiftl t1)`, `|z|, |c| < q`,
    `t1` coefficients in [0, 1023], and any `f_i` transforming to the rows of `u`, the output as a
    polynomial over `Z_q` is `(sum_i f_i * z_i - c * (2^13 * t1)) mod (X^256 + 1)`.
  Bounds are derived: the difference is below 5q (no int32 wrap in `poly_sub`, inside `reduce32`'s
  precondition), and `t1 << 13` is at most `1023 * 8192 = q - 1`, so the shift does not overflow and
  feeds the forward transform's `|coeff| < q` window. A reusable `invntt_preduce_cong` carries the
  reduce-then-inverse tail for any input whose coefficients meet `reduce32`'s precondition. The
  oracle gate in `Ver_Bridge.thy` asserts `ver_row_ring`, `ver_row_fips` and `invntt_preduce_cong`
  depend on exactly `holds_by_evaluation`, and the new arithmetic lemmas (`sint_shl13`,
  `negconv_int_neg`, `Poly_of_int_neg`) on none (`row_term`, also new, depends on
  `holds_by_evaluation` through the forward transform). Mutation, unscripted, by the reviewer:
  `psub` with `+` breaks the `poly_sub` step of `ver_row_fips`, and `pshiftl` by 12 breaks
  `pshiftl_val`; both definitions are used, and both are broken proofs rather than refuted
  statements.

  The aliased `poly_sub` form proven here is also what the signer uses
  (`polyveck_sub(&w0, &w0, &h)`), so that call is now covered as well.

  After a review (2026-10-09), the loop specs also state that their inputs come out unchanged:
  `polyvec{l,k}_pointwise_poly_montgomery` (the transformed challenge and secrets, which the signer
  reuses for three calls and across rejection iterations), the matrix loop (A and the vector), and
  the aliased forms. Before that fix, reusing those operands was not covered by any proof.

  Scope: A-ROW in ASSUMPTIONS, items 1-5.

  With that: each of the seven polynomial products ML-DSA-44's reference C computes (keygen `A*s1`;
  signing `A*y`, `c*s1`, `c*s2`, `c*t0`; verification `A*z`, `c*(2^13*t1)`) runs through C functions
  SAW proves equal to Cryptol models on the `-O0 -fwrapv` bitcode, and Isabelle proves those models
  compute the corresponding product in `R_q`, trusting the code generator for the twiddle tables.
  The order of the calls in `sign.c` and the input ranges are read from the source, not proven. The
  absence of C undefined behaviour on the default build was argued here; since 2026-10-11 it is
  mechanized for the poly.c / polyvec.c functions (next entry) and stays argued for the inverse NTT
  and the transform wrappers.

- **`sign.c` key generation, verification and signing composition. DONE 2026-10-21 / 2026-10-22.** `sign.c` vendored (with `sign.h`,
  `packing.h` and `common/randombytes.h`). `proof/saw/sign_compose.saw` (in `make saw`, about 42 min with signing,
  including `mldsa_ntt.saw`) proves `crypto_sign_verify` returns `MLDSA_Sign::verify`: the proven
  arithmetic is used through its specs, and hashing, unpacking, the challenge sampler, matrix
  expansion, `use_hint`, `pack_w1` and the z norm check are assumed specs with opaque outputs
  (A-SIGN). Seven wrong compositions fail. This moves the verification call-order rows of
  COMPOSITION.md from SOURCE to PROVED. Key generation the same way (`crypto_sign_keypair`, random
  bytes bound through SAW ghost state, five mutants fail). Scope: 32-byte messages, empty context.
  Signing added 2026-10-22: `crypto_sign_signature` writes `MLDSA_Sign::sig_at` for the accepted
  pass, proved for pass 0 accepted and for pass 0 rejected at each of the four checks with pass 1
  accepted. The loop's exit checks get specs that read a concrete verdict per call from SAW ghost
  state and assert it against the opaque check, so the branches are concrete; the top-level spec
  assumes the matching model fact. Eight wrong compositions fail, including one with no model
  assumption. Three or more passes are not proved (that needs a loop invariant).

- **Second C semantics for `reduce.c`. DONE 2026-10-19.** `proof/autocorres2/` (`make ac2`) runs
  AutoCorres2 on the vendored `reduce.c` and proves `montgomery_reduce`, `caddq`, `reduce32` and
  `freeze` equal to the lifted Cryptol models with no UB guard on their windows, so the C-parser's
  reading of the source and SAW's reading of the bitcode agree on these functions. On the way:
  AutoCorres2's default signed word abstraction reports UB in `montgomery_reduce` where C has none
  (A-AC2 item 5). Next: `ntt.c` and `poly.c` leaves, then the `sign.c` sequences in Isabelle over
  AutoCorres2, which would move COMPOSITION.md call-order rows from SOURCE to PROVED.

- **Unpack output ranges. DONE 2026-10-12.** `proof/saw/poly_ranges.saw` (in `make saw`, about 7 s)
  proves on the default bitcode that `polyt1_unpack`, `polyt0_unpack`, `polyeta_unpack` and
  `polyz_unpack` produce coefficients in [0, 1023], [-4095, 4096], [-5, 2] and [-(2^17 - 1), 2^17]
  for any input bytes, with mutants one tighter at each end that fail. This moves the ranges of t1, t0,
  s1, s2 (signing), z and y from read-from-source to proved, except for the call sites. Not done:
  `rej_uniform`, `rej_eta` (a one-call spec timed out in z3 and yices; bitwuzla needs macOS 15) and
  `poly_challenge` (unbounded rejection loop).

- **No overflow on a normal build, for the polynomial layer. DONE 2026-10-11.** The products above
  were proven on `-fwrapv` bitcode, with no-UB on a normal build argued from the Isabelle bounds.
  `proof/saw/poly_nsw.saw` (`make poly-nsw`) now runs the same poly.c / polyvec.c functions on the
  default bitcode, where signed add/sub/mul are `nsw` and overflow is a proof obligation:
  `poly_pointwise_montgomery` (disjoint and `c == b`), `poly_add` and `poly_sub` (`c == a`),
  `poly_reduce`, `polyvecl_pointwise_acc_montgomery`, `polyvec_matrix_pointwise_montgomery`,
  `polyvec{l,k}_pointwise_poly_montgomery` (disjoint, and `r == v`), `polyveck_sub`,
  `polyveck_reduce`, over `montgomery_reduce` and `reduce32`. Given pointwise operands within 9q,
  SAW shows no overflow and every callee precondition met, and carries the output bounds (below q,
  4q, 5q, then q after reduction) from call to call. The specs state bounds only; functional
  equality stays with `mldsa_ntt.saw`, and `scripts/check_wrapv_diff.sh` checks the two builds are
  the same IR up to `nsw` / `inbounds`. Each spec has a widened-bound mutant that SAW rejects, and
  one more verifies the accumulator against a `poly_add` that needs `|a| < 2q`, which must fail at
  the third add, so the carried bound is tested too.

  Two things were needed to make it run in 30 minutes on z3 (1889 s, exit 0, 2026-10-11, Apple M2
  Max, macOS 13.7, Apple clang 14.0.3; on the pinned clang 17 in CI verify run 38100891287, exit 0
  in about 48 min). The `nsw` check on the int64
  multiply is a 128-bit multiplier-equivalence goal that yices, cvc5 and ABC each fail to close in
  120 s (z3: about 40 s); it holds for all 32-bit operands, so it is proved once and used as a
  rewrite rule. And Crucible keeps every earlier call's checked precondition as a hypothesis, so
  the per-call goals keep only the two input-bound hypotheses (`retain_hyps`), which only weakens
  what is assumed.

  Scope: the inverse NTT stays argued; `ntt` is `ntt_nsw.saw`; the transform wrappers and loops are
  not run on the default bitcode; the 9q operand bound comes from `ntt_out_bounded` and, for A, from
  `poly_uniform`'s mask (read); `poly_shiftl`'s shift has no IR flag, and its C11 condition is
  checked as arithmetic on the `t1` range, which is read from the source. A-ROW item 3.

### What it unlocks

Done as of 2026-10-09: the matrix-vector product and verification's `A*z - c*t1*2^d` (above).
The remaining destination is **ML-DSA signature verification end to end**. Verify is the tractable
half of the scheme, deterministic with no rejection-sampling loop on the hot path, and
`make_hint`/`use_hint` are already verified on the Rust side. The boundary is SHAKE, assumed at a documented interface or imported. That would support a claim nothing
else in this tree supports: the deployed C for ML-DSA verification is machine-checked equivalent to
FIPS 204 Algorithm 8, modulo an assumed Keccak.

### Considered and not chosen

Constant-time / secret-independence (see v3) is serious but a different toolchain (Jasmin, ct-verif)
and reuses none of this. Descending to the AVX2 assembly would retire the compiler-correctness
assumption, which is real, but buys no composition: it leaves the same isolated results one level
down.

## Non-goals (for now)
- Whole-algorithm ML-DSA *signing* (rejection sampling, randomness). Verification is scoped in v4.
- Multiple new implementations at once.

## Disclosure
- OF-1 (`montgomery_reduce` doc-comment strict-bound off-by-one at an endpoint) and OF-2 (`reduce32`
  doc-comment low-end bound `-6283008` reachably `-6283009` under its one-sided precondition) were
  **disclosed 2026-06-09 as pq-crystals/dilithium#114** (origin; PQClean is archiving; mldsa-native /
  liboqs are downstream). The AVX2 path has no `reduce.c`, so the comments don't repeat there. Both are
  doc/contract issues, not miscomputations. Next: await maintainer response, then offer a PR for their
  preferred phrasing.
