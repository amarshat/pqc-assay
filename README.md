<p align="center">
  <img src="assay-logo.png" alt="PQC-Assay, C = spec" width="260">
</p>

<h1 align="center">PQC-Assay</h1>

<p align="center">
  <a href="https://github.com/amarshat/pqc-assay/actions/workflows/verify.yml"><img src="https://github.com/amarshat/pqc-assay/actions/workflows/verify.yml/badge.svg" alt="verify"></a>
  <a href="https://github.com/amarshat/pqc-assay/actions/workflows/saw.yml"><img src="https://github.com/amarshat/pqc-assay/actions/workflows/saw.yml/badge.svg" alt="saw"></a>
  <a href="https://github.com/amarshat/pqc-assay/actions/workflows/rust.yml"><img src="https://github.com/amarshat/pqc-assay/actions/workflows/rust.yml/badge.svg" alt="rust"></a>
  <a href="https://github.com/amarshat/pqc-assay/actions/workflows/cap.yml"><img src="https://github.com/amarshat/pqc-assay/actions/workflows/cap.yml/badge.svg" alt="cap"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-blue.svg" alt="MIT"></a>
  <img src="https://img.shields.io/badge/Isabelle-2025--2-9cf.svg" alt="Isabelle2025-2">
  <img src="https://img.shields.io/badge/SAW-1.5.1-orange.svg" alt="SAW 1.5.1">
  <a href="https://doi.org/10.5281/zenodo.21178811"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.21178811.svg" alt="DOI"></a>
</p>

PQC-Assay machine-checks unmodified post-quantum reference C against specifications written from
the standards. SAW proves the C equal to a Cryptol model, Galois's `cryptol-to-isabelle` lifts that
model into Isabelle, and Isabelle proves the lifted model equal to the mathematics. It is the
toolchain Apple used for its 2026 `corecrypto` work; none of Apple's code or theories are used here.

There are two targets. The first is ML-DSA-44 (FIPS 204) in PQClean's reference C. The chain reaches
from the C functions to ring arithmetic in `R_q = Z_q[X]/(X^256+1)`, and `sign.c` is proved to
compose those functions. Apple's `corecrypto` proofs already cover ML-DSA signing end to end on
Apple's code: their loop proof covers every iteration up to a counter bound, and they verify Keccak
and the samplers, which are assumed here. So this repo's ML-DSA work is an independent check of a
different code base, not a first. The second target, and the current main line, is HQC (selected by
NIST in 2025): the polynomial multipliers (reference, AVX2, additive FFT) and, for v5.1.0, the decoders,
decryption and the PKE round trip, conditional on the decoding-failure event and with SHAKE256 assumed. Writeup on the ML-DSA side:
[The ML-DSA reference NTT multiplies polynomials: C functions to models, models to the ring](https://amarshat.github.io/pqc-assay/writeup/ml-dsa-ntt-multiplies.html).

> **Where the proofs stop.** Each C function is proved equal to its model, and Isabelle proves that
> a composition of those models computes the product. That `sign.c` composes the functions that
> way, on those buffers, is proved for key generation, verification, and signing up to one rejected
> pass of the `goto rej` loop, with hashing, unpacking, sampling, packing and hints taken as assumed
> specs. The input ranges the theorems assume are read from the C. Every hypothesis of the product theorems, and whether a proof or a
> source line discharges it, is listed in [`docs/COMPOSITION.md`](docs/COMPOSITION.md).

## Proved (ML-DSA-44)

Each row means a pinned tool exited 0 on the stated property, in `make verify` unless noted.

| Property | Checked by |
|---|---|
| `reduce.c` (`montgomery_reduce`, `reduce32`, `caddq`, `freeze`) ≡ Cryptol, no signed overflow in range | SAW + z3 |
| `reduce.c` models meet their contracts (residue mod q, output windows) | Isabelle |
| `reduce.c` under a second C semantics: the AutoCorres2 (C-parser) abstraction of each function takes no undefined-behaviour guard on the contract windows and returns the value of the same Cryptol model | Isabelle + AutoCorres2, `make ac2`; separate setup, not in `make verify` |
| each C function on the product paths ≡ its Cryptol model (`-fwrapv` build): `ntt`, `invntt_tomont`, pointwise, add, sub, shift, reduce, the accumulator, the wrappers and the vector and matrix loops; loops leave their inputs unchanged | SAW |
| the Cryptol models lift to the Isabelle models used below | `make lift-check` regenerates and diffs |
| forward NTT model ≡ FIPS 204 forward NTT mod q | Isabelle `ntt_bridge` on `[0,q)`, `ntt_signed_correct` on `\|coeff\| < q` |
| inverse NTT model ≡ FIPS 204 inverse NTT mod q, scaled by `mont/256` (`mont` = 2³² mod q) | Isabelle `invntt_bridge` on `[0,q)`, `invntt_signed_correct` on `\|coeff\| < q` |
| no int32 overflow in the NTT models (forward on `±(2³¹−2²⁷)`, inverse on `\|coeff\| < q`) | Isabelle `ntt_overflow_free`, `invntt_overflow_free` |
| model composition `invntt(pointwise(ntt a, ntt b))` = `a*b` in `R_q`, for `\|coeff\| < q` | Isabelle `ntt_mult_correct`, `ntt_mult_ring` |
| model composition `invntt(preduce(acc u v))` with `v = ntt y` = `sum_i f_i*y_i` in `R_q` (`f_i` any polynomial whose NTT is row entry i of `A_hat`, which exists) | Isabelle `acc_mult_fips`, `acc_mult_ring`, `acc_mult_ring_ex` |
| model composition for verification's row, `A*z - c*t1*2^13`, FIPS form and in `R_q` | Isabelle `ver_row_fips`, `ver_row_ring` |
| `negconv` is multiplication in `R_q`; the NTT locale has a model at the ML-DSA parameters | Isabelle `negconv_is_mult`, `mldsa_model` |
| default build, polynomial layer: no signed-overflow UB in pointwise, add, sub, reduce, accumulator and the loops on the product paths, given pointwise operands within 9q (= 75423752) | SAW + z3, `make poly-nsw`, 48 min on CI's clang 17 |
| output ranges of `polyt1_unpack` [0, 1023], `polyt0_unpack` [−4095, 4096], `polyeta_unpack` [−5, 2], `polyz_unpack` [−(2¹⁷−1), 2¹⁷], for any input bytes, default build | SAW + z3, `make saw` |
| `sign.c`, verification: `crypto_sign_verify` returns the composition in `MLDSA_Sign.cry`, so the buffer it hands to `use_hint` is `caddq(invntt(reduce(A*ntt(z) - ntt(c)*ntt(t1 << 13))))` on the unpacked `z`, `c`, `t1` and the expanded `A`; callees outside the proofs are assumed specs with opaque outputs (A-SIGN); 32-byte messages, empty context | SAW + z3, `make saw` |
| `sign.c`, key generation: `crypto_sign_keypair` writes the `pk`, `sk` of the composition in `MLDSA_Sign.cry` for whatever bytes `randombytes` returns, so `t1`, `t0` come from `power2round(caddq(invntt(reduce(A*ntt(s1))) + s2))`; same assumed-spec boundary | SAW + z3, `make saw` |
| `sign.c`, signing: `crypto_sign_signature` writes the signature of the accepted pass of the composition in `MLDSA_Sign.cry` (`z = reduce(invntt(ntt(c)*ntt(s1)) + y)`, `w0 - c*s2`, `c*t0`, hint, packing) when pass 0 is accepted, and when pass 0 is rejected at any of its four checks and pass 1 is accepted; same assumed-spec boundary, 32-byte messages, empty context | SAW + z3, `make saw` |

## Proved (HQC)

Targets: `target/hqc/`, the official HQC v5.0.0 reference `gf2x.c`, and `target/hqc-5.1/`, the v5.1.0
reference (current release), both unmodified, for hqc-1, hqc-3 and hqc-5. Every SAW spec has a mutant that
must fail; the 69 of the v5.0.0 multiplier rows are all rejected, and each v5.1.0 run logs its own count
(`proof/hqc51/logs/`, checked by `scripts/run_saw_logged.sh`). Out of band, `make hqc-c-mutants`
runs the unchanged hqc-1 scripts against six one-line source mutants of copies of the C: four of the five
reference mutants are caught in 147 to 159 s at the level the change belongs to, the schoolbook mutant is
caught in 54 s with the leaf tactic swapped from `rme` to `abc` (no result in 1200 s under `rme`); of the two
AVX2 mutants, the `karat_mult_1` one is caught in 8 s with the same swap (no result in 1200 s under `rme`)
and the `divide_by_x_plus_one_256` one got no result from z3 in 1200 s, nor in 4 h on a second machine,
with symbolic inputs; with both inputs fixed to one concrete value it is caught in 364 s, and the same
concrete script passes on the unmodified C in 701 s (A-HQC item 15 in `docs/ASSUMPTIONS.md`). `make hqc` runs SAW at `-v 3`
(A-HQC item 12 says why) and took 27 min 57 s and 34 min 24 s in two runs
(2026-10-24 and 2026-10-25, all steps, exit 0; the encoder scripts alone take 84 s, 134 s and 347 s) and `make hqc-isabelle`
about 30 s on an Apple M2 Max; on an otherwise idle Apple M4 Pro (macOS 15.8) `make hqc` took 21 min 30 s
the same day, exit 0.

| Property | Checked by |
|---|---|
| `schoolbook_mul(s)` = the Karatsuba model `km<s>` at each leaf size, and `km<s>` = Cryptol's `pmult` there (cross-check) | SAW + rme (algebraic normal form over GF(2)), `make hqc` |
| `karatsuba_mul(s)` = `km<s>` at every size it reaches, up to the full 277, 561 and 901 words, with every `tmp_buffer` access in bounds; `vect_mul`'s buffer of `16 * VEC_N_SIZE_64` words is enough | SAW + z3, children as proved overrides, `make hqc` |
| `vect_mul` = `vmul`, the model folded mod x^n − 1, for every input | SAW + z3, `make hqc` |
| the Cryptol models lift to the Isabelle models used below | `make lift-check` regenerates and diffs |
| `vmul a b` = `(a * b) mod (x^n − 1)` over GF(2), for inputs of degree below n (n = 17669, 35851, 57637) | Isabelle `HQC_P1/P3/P5.vmul_correct`, no oracle (`HQC_Gate`), `make hqc-isabelle` |
| `gf.c`: `gf_carryless_mul` = `pmult`, `gf_reduce` = `pmod` by 0x11D for every 16-bit input, `gf_mul`, `gf_square`, and `gf_inverse` = a^254 (the inverse of every nonzero a) in GF(2^8) | SAW + z3, `make hqc` |
| `reed_solomon_encode` writes a Reed-Solomon codeword: the message in the top k bytes, and the codeword polynomial vanishes at α^1 … α^2δ (α = 2), which fixes the parity bytes; [46,16], [56,24], [90,32] | SAW + rme, `make hqc` |
| `reed_muller_encode` writes the duplicated RM(1,7) code: for each of the n1 message bytes, n2/128 copies of the 128 values of the affine function the byte defines over F_2^7 (a property, not the C's generator masks); n2/128 = 3, 5, 5 | SAW + z3, `make hqc` |
| `code_encode` (the concatenated code) writes the Reed-Muller encoding of a Reed-Solomon codeword that carries the k message bytes, with the two encoders as proved overrides and the zeroizing `memset` executed | SAW + z3, `make hqc` |
| `reed_muller_decode` = `rmDecode`, a step-for-step model of the C (expand the n2/128 copies into 128 counters, seven Hadamard butterfly passes in 16-bit arithmetic, subtract 64·n2/128 from entry 0, take the first largest absolute value with bit 7 for its sign), with `expand_and_sum`, `hadamard` and `find_peaks` proved first and used as overrides; and the model decodes every error-free block the encoder model writes back to its byte. Error correction is the next row | SAW + bitwuzla, `make hqc-rmdec` |
| the Reed-Muller decoder model corrects errors: if block i of the input differs from the RM(1,7) codeword of byte i (`rmCodeword`, the encoder model above) in fewer than 32·n2/128 bit positions, counted over its n2/128 copies, `rmDecode` returns those bytes (`rm_decode_correct`, on the lifted model, for 1 ≤ n2/128 ≤ 16). The bound is exact: at weight 32·n2/128 a tie between two peaks can give the wrong byte (a concrete block, checked in Cryptol). With the row above this is a statement about `reed_muller_decode` | Isabelle, `make hqc-rm-isabelle` |
| the Reed-Solomon decoder steps equal models (`RSDec.cry`): `compute_roots` and `fft` (`fft.c`) against what they compute (σ evaluated at every field element by the additive FFT, then error[j] flipped exactly when σ(α^−j) = 0), for σ of degree ≤ δ with byte coefficients as the decoder passes it; `compute_syndromes`, `compute_z_poly` and `correct_errors` step for step as they stand; `compute_elp` (Berlekamp) and `compute_error_values` in the split form of `proof/hqc/rs_split.c`, where each loop body is its own function (cut out of `reed_solomon.c` by the generator): every piece against its model piece, then the split function from the proved pieces. and `reed_solomon_decode` (split form) equals `rsDecode`, the composition of those models, with every step as a proved override. These are models of the C, not a statement that the decoder corrects errors | SAW + bitwuzla, z3, rme, `make hqc-rsdec` |
| HQC v5.1.0 (current release): GF(2^8) mod 0x11B with α = 3 (`gf.c`); `reed_solomon_encode` writes a Reed-Solomon codeword (message in the top k bytes, roots 3^1 … 3^2t, `RS51.cry`); and the Reed-Solomon decoder: every step (`compute_syndromes`, Berlekamp `compute_error_locator_polynomial` in split form, `evaluate_poly_at_powers`, `compute_error_positions`, `batch_inverse`, Forney `correct_errors`) and `reed_solomon_decode` (split form) equal step-for-step models (`RSDec51.cry`) | SAW + bitwuzla, z3, `make hqc51-gf`, `make hqc51-rsdec` |
| HQC v5.1.0: `reed_muller_encode` and `reed_muller_decode` (with `expand_and_sum`, `hadamard`, `find_peaks`) equal the v5.0.0 models composed with a bit reversal within each byte (`RM51.cry`); and the decoder model corrects every block within distance 32·n2/128 − 1 of the v5.1.0 codeword of its byte (`rm_decode51_correct_dist`, from `rm_decode_correct` and the fact that the bit reversal preserves distance) | SAW + bitwuzla, `make hqc51-rmdec`; Isabelle, `make hqc-rm-isabelle` |
| HQC v5.1.0 Reed-Solomon decoder model: if the received bytes differ from a word with roots 3^1 … 3^2t in at most t positions, `rsDecode` returns that word's top k bytes (`rsDecode51`, Isabelle, through syndromes, Berlekamp-Massey, error positions and Forney at GF(2^8) mod 0x11B); with the Reed-Muller layer, `rsDecode (rmDecode51 w)` returns the message when `isRS cs` and at most t RM blocks are bad (`code_decode51_correct_full`) | Isabelle, `make hqc51-dec-isabelle` (session `HQC_RS51`, gated) |
| HQC v5.1.0 C `code_decode` equals `rsDecode (rmDecode51 em)`, and C `hqc_pke_decrypt` equals `rsDecode (rmDecode51 (v ^ take (vmul y u)))` with y the output of the y sampler (assumed, see below) | SAW + z3, `make hqc51-codedec`, `make hqc51-decrypt` |
| HQC v5.1.0 decryption, conditional: C `hqc_pke_decrypt` equals `pkeDec51`; for u = r1 + h r2, v = Truncate(Enc(m) + s r2 + e), s = x + h y, decryption returns m when at most t Reed-Muller blocks of Enc(m) + Truncate(x r2 + r1 y + e) decode to the wrong byte (`decrypt51_hqc1/3/5`; the event the failure-rate analysis bounds, its probability not addressed) | SAW `make hqc51-decrypt`; Isabelle `make hqc51-final-isabelle` |
| HQC v5.1.0 PKE round trip, conditional: the vendored C `hqc_pke_keygen`, `hqc_pke_encrypt` and `hqc_pke_decrypt` called in sequence (`roundtrip51`) return the message, with SHAKE256 and the three `vector.c` samplers (`vect_set_random`, `vect_sample_fixed_weight1/2`) assumed as uninterpreted functions of the XOF state, when the sampled vectors have degree below n and at most t Reed-Muller blocks decode wrongly, for every message, whenever key generation and encryption return (partial correctness) (`Inst51_Close.rt51_inst_hqc1/3/5`, whose conclusion is the SAW postcondition's term itself: the decoder and encoder are the named definitions `dec51_<p>`, `enc51_<p>` of `Inst51.cry`, lift-checked; no codeword or byte-lemma hypothesis). What is read rather than proved is listed in docs/ASSUMPTIONS.md, A-HQC51-CODE; the joins on this row: the vendored Berlekamp-Massey spec is entered after its equality to the split form (`bm_equiv51`) and the split form's spec are proved in the same SAW run on the same bitcode, since SAW cannot compose the two (since 2026-12-18 checked by `scripts/hqc51_bm_join_check.py`); and the SAW term, with the SHAKE256 terms in place of the vectors, is an instance of the Isabelle conclusion (since 2026-12-18 checked by script: both name `Goal51.rtGoal51_<p>`, `Goal51_Close.rt51_goal_hqc<p>` quantifies all seven arguments, `scripts/hqc51_goal_check.py`) | SAW `make hqc51-decrypt`; Isabelle `make hqc51-final-isabelle` |
| HQC v5.1.0 sampler range (hypothesis (i)): on the decrypt bitcode, with `xof_get_bytes` assumed (fresh output and state), `vect_set_random` and `vect_sample_fixed_weight2` leave no bits at or above n, `barrett_reduce` < n for every 32-bit input, and `vect_sample_fixed_weight1` does too given one assumed spec (the rejection loop of `vect_generate_random_support1` leaves entries below n, checked on the bitcode by `scripts/hqc51_support1_check.py`: every store into the support array is a `barrett_reduce` result); `Samp51.rt51_samp_hqc1/3/5` is the round trip with these postconditions as hypotheses. Range only: that each sampler is a function of the XOF state is the main chain's assumption | SAW + bitwuzla `make hqc51-samp`; Isabelle `make hqc51-final-isabelle` (gated) |
| HQC v5.1.0 encoder model writes a codeword: for every message, `rsEnc51 rsGen51_<p> msg` has the roots 3^1 … 3^2t and the message in its top k bytes (`RSEnc51_Correct.rsEnc51_hqc1/3/5`; the LFSR step is one step of division by the generator; `rsGen51_<p>` is checked against `RS_POLY_COEFS` and used by name in the SAW scripts) | Isabelle `make hqc51-final-isabelle` (session `HQC_RS51`, gated) |
| HQC v5.1.0 byte lemma: serializing and parsing back the 64-bit word arrays is the identity when no bit at or above n is set (`Ser51.ser277/ser561/ser901`) | Isabelle `make hqc51-final-isabelle` (session `HQC_FINAL`, gated) |

Together: on inputs stored the way HQC stores them (no bit at or above n), the reference `vect_mul`
multiplies in GF(2)[x]/(x^n − 1). The v5.0.0 GF(2^8) and Reed-Solomon rows use the field of v5.0.0 and of
the 2025-08-22 HQC specification (0x11D); the v5.1.0 rows use 0x11B, the field of the 2026-10-12
specification. `vect_mul` does not
depend on it. The compiler (`-O0`), SAW, `cryptol-to-isabelle` and Isabelle are
trusted; see A-HQC in [`docs/ASSUMPTIONS.md`](docs/ASSUMPTIONS.md).

### The AVX2 implementation

Target: `target/hqc/avx2/`, the x86-64 `gf2x.c` of the same v5.0.0 commit, cross-compiled at `-O0`
with Homebrew clang 22. For hqc-1 and hqc-3 the gated proof is of the source after the maintainers'
one-line fix for OF-5 (`W0` and `W2` one vector larger, applied to a copy at build time; the vendored
file is untouched), because the shipped source reads one word past those arrays and SAW stops there;
hqc-5 is proved as shipped. The bitcode is rewritten in two documented places (A-HQC item 12): every
`poison` operand becomes a load from its own fresh global, which the specs give symbolic contents,
so the proofs hold for every value of the lanes LLVM leaves undefined; and two negative constant
GEPs become byte offsets. `make hqc-avx` runs SAW at `-v 3`; all 23 mutants are rejected (2026-10-25:
exit 0, 68 min for the three sets on a busy M2 Max; hqc-1 alone 267 s idle; the earlier zero-lane,
slack configuration took 58 min idle: 263, 1167, 2062 s).
`make hqc-avx-asis` (out of band) proves the source as shipped with one vector of symbolic slack on
the two arrays, which shows the word read never reaches the result (A-HQC item 12, OF-5); it passed
on 2026-10-25 for all three sets (exit 0, 4111 s on the busy machine).

| Property | Checked by |
|---|---|
| `karat_mult_1` (nine `pclmulqdq`, 4 words) = the reference leaf model `km4` | SAW + rme, `make hqc-avx` |
| `karat_mult_2/4/8` (and `_16` for hqc-3/5) = `km8` … `km64`, each with the level below as a proved override | SAW + z3, `make hqc-avx` |
| `karat_mult3` (hqc-1/3, three-way) = `k3step`, `karat_mult_5` (hqc-5, five-way, 35 static arrays allocated uninitialised) = `k5step` | SAW + z3, `make hqc-avx` |
| `toom_3_mult` = `toom3` (hqc-1/3, y = x^64) or `toom5` (hqc-5, y = x^256), its 13 static arrays starting with arbitrary contents; for hqc-1/3 two of them carry one vector of IR slack because of the over-read reported as OF-5 (A-HQC item 12), for hqc-5 none | SAW + z3, `make hqc-avx` |
| `vect_mul` writes the `VEC_N_SIZE_BYTES` bytes of `vmulA a b` = `fold` of the Toom product, for every input | SAW + z3, `make hqc-avx` |
| the AVX2 Cryptol models lift to the Isabelle models used below | `make lift-check` |
| `vmulA a b` = `(a * b) mod (x^n − 1)` over GF(2), for inputs of degree below n; `k3step`, `k5step`, `toom3` (any third size ≥ 4) and `toom5` are proved as generic lemmas | Isabelle `AVX_P1/P3/P5.vmulA_correct`, no oracle (`HQC_Gate`), `make hqc-isabelle` |

Together with the reference rows: on inputs of degree below n the reference and the AVX2 `vect_mul`
compute the same polynomial, so they agree on the `VEC_N_SIZE_BYTES` bytes the AVX2 function writes
(the reference writes `VEC_N_SIZE_64` whole words; the AVX2 one leaves the rest of its 284-, 572- or
936-word output buffer untouched). SAW's `pclmulqdq` semantics are trusted and three AVX intrinsics
(unaligned load, per-lane shifts) have assumed specs; A-HQC item 12 lists them with the IR
normalizations.

### The additive-FFT multiplier

`target/hqc-fft/gf264_ref/` vendors the GF(2^64) reference of the additive-FFT HQC multiplier (Chen,
Chiu, Peng, Yang, TCHES 2026; public domain, commit c94c84d). `make hqc-fft`, `make hqc-fft-3` and
`make hqc-fft-5` prove the C against the Cryptol model in `model/cryptol/hqc-fft/` at the three HQC
lengths, routine by routine (the 64 x 64 carry-less leaf, GF(2^64) multiplication modulo x^64 + x^4 +
x^3 + x + 1, the Karatsuba ladder, the pointwise product, the butterfly kernels and the 9-, 10- and
11-stage networks, the F2-linear `encode_64`/`decode_64`, the basis conversions `bc_1`/`ibc_1` at 16384
to 131072 bits), then the entry points (`polymul_280U64_*`, `polymul_576U64_*`, the generic
`polymul_input_transform`/`polymul_output` at 1024 words) as the composition of those routines with
their proved specifications assumed. Every script exited 0 in its own SAW process (rerun 2026-10-27, one
bit-flip mutant per spec rejected; per-script times and the two machines in A-HQC-FFT item 3 of
`docs/ASSUMPTIONS.md`): hqc-1 762 s and hqc-3 5724 s on the M4 Pro, hqc-5 14158 s with an 18.5 GB peak on
the M2 Max. The specifications live in `proof/hqc-fft/specs.saw`, and `scripts/hqc_fft_links.py` checks
that every assumed one is proved by a script of the same target (item 8). `decode_64` is proved on a
copy with a two-line repair (item 7); `make hqc-fft-asis` proves the shipped file with slack after its
output and shows that SAW rejects it without. A native differential test is in
`scripts/hqc_fft_native/` (item 6), and the source mutants in `scripts/hqc_fft_c_mutants.sh` (item 9). Isabelle
(`make hqc-fft-isabelle`, exit 0) proves the composed model is polynomial multiplication at all three
sizes: `mulT`, `mulT3` and `mulT5` applied to the input transforms give the product of the operands in
GF(2)[x] (A-HQC-FFT item 10), with no hypothesis: the batch forms of the encoder and decoder that SAW
proves the C against equal the index forms the theory uses, proved in Isabelle at all three sizes
(item 12).
The artifact's HQC integration (`target/hqc-fft/hqc_wiring/gf2x.c`, its `vect_mul`, linked here
against `gf264_ref`) is proved end to end (item 11): `make hqc-fft-wire` (SAW, exit 0) proves
`vect_mul` equal to the Cryptol `vmulF1/3/5`, and `Uncond.vmulF1/3/5_correct_unc` (Isabelle) proves that
for inputs of degree below n that is `(a * b) mod (x^n - 1)`, the same statement as the reference
and AVX2 theorems. Not done: the AVX2/NEON FFT multipliers the artifact deploys.

## Checked once, not gated

This row met the bar above once but is not re-run and has no mutant that must fail, so it does not
meet the mutant policy the Proved table holds to.

| Property | Checked by |
|---|---|
| default build, forward NTT: no signed-overflow UB, and ≡ model, on `±(2³¹−2²⁷)` | SAW + bitwuzla, `make ntt-nsw`; one run, 12.5 h, 2026-07-10, before `poly.c` was vendored |

## Not proved

| Item | Status |
|---|---|
| HQC: SHAKE256 and the samplers (uninterpreted), the KEM around the PKE, the probability that at most t Reed-Muller blocks decode wrongly, and v5.0.0 Reed-Solomon correctness | not started; see A-HQC51-CODE |
| HQC v5.1.0: `is_zero` and `make_nonzero_mask` as shipped (an empty inline asm SAW cannot run) behave as on the build without the asm | proved on the asm-free build, not for the shipped bitcode (the vendored decoder functions themselves are proved; the split copies are no longer in the main chain); A-HQC51-CODE |
| HQC: the split `compute_elp`, `compute_error_values` and `reed_solomon_decode` of `proof/hqc/rs_split.c` equal the vendored functions | tested (`proof/hqc/rs_split_test.c`, 6000 cases per parameter set, `make hqc-rsdec`), not proved; the moved code is the vendored text, the glue between the pieces is not checked by a tool |
| HQC: what `reed_muller_decode` returns for a block 32·n2/128 or more bit positions from every codeword | not proved; the model fixes it (first largest peak), nothing about which byte that is |
| signing in `sign.c` when the `goto rej` loop runs three or more passes | not proved (one and two passes are, above); [`docs/COMPOSITION.md`](docs/COMPOSITION.md) |
| input ranges the theorems take, at the call sites: that `packing.c` and `poly_uniform_gamma1` get `t1`, `t0`, `s1`, `s2`, `z`, `y` from the unpack functions above; `\|A\| < 9q` (23-bit mask in `rej_uniform`), keygen's `s1`, `s2` (`rej_eta`) and `\|c\| <= 1` (`poly_challenge`) | read from the source (the three samplers are not verified) |
| two builds are the same program apart from `nsw` / `inbounds` flags | checked by a script (`scripts/check_wrapv_diff.sh`), not proved |
| default build: inverse NTT and the `poly_ntt` / `poly_invntt_tomont` wrappers have no signed-overflow UB | argued from the `-fwrapv` proofs and the Isabelle bounds |
| default build: `poly_shiftl` has no signed-shift UB | argued from the `t1` range (clang emits a plain `shl`, so SAW cannot see it) |
| the compiler | trusted (`-O0`) |
| sampling, rounding, hints, packing (other than the unpack output ranges above), hashing; constant time | not claimed |

The 9q operand bound comes from Isabelle's `ntt_out_bounded` for transform outputs and from the
23-bit mask in `rej_uniform` for A (read from the source). The Isabelle theories contain no `sorry`,
`oops` or `smt`, and CI greps `spec/`, `afp/` and `proof/` for `sorry`/`oops`/`admit` on every push. They use `by eval`, which
trusts the code generator, 88 times (85 in `make verify`), for the twiddle tables and a few gcd
facts. Every NTT theorem in the Proved table depends on it (OF-4, measured with `Thm_Deps.all_oracles`);
`negconv_is_mult` does not. Results are claimed for the pinned checkers: SAW 1.5.1,
`cryptol-to-isabelle` from the same release, Isabelle2025-2, AFP 2026-06-05.

Along the way we found two off-by-one errors in the bounds documented in PQClean's `reduce.c`
(OF-1, `montgomery_reduce`; OF-2, `reduce32`). Neither causes a miscomputation. Both were reported
upstream as pq-crystals/dilithium#114.

## Other targets

ML-KEM-512 (FIPS 203) goes through the same pipeline on PQClean's `ml-kem-512/clean`:
`montgomery_reduce`, `barrett_reduce` and the forward and inverse `ntt` ≡ Cryptol (SAW, run in
`saw.yml`), and the forward NTT model ≡ the FIPS 203 degree-2 residue transform (Isabelle
`ntt_residue`, in `make verify`). The inverse's FIPS 203 correctness is not done, and the no-overflow
step is argued (int16 operands cannot overflow int32).

For the RustCrypto `ml-dsa` crate (Rust, via MIR), the crate's field arithmetic and NTT layers in SAW over
`mir-json`. Its hard step, Barrett reduction on products below `2^46`, stalls every bit-blaster SAW
ships; it is closed with bitwuzla (`make barrett-solver`) and separately in Isabelle with no oracle
(`make barrett`).

Q-SEAL ([`docs/qseal/QSEAL-v0.1.md`](docs/qseal/QSEAL-v0.1.md), [`qseal/`](qseal/)) is a hybrid
ECDSA P-256 + ML-DSA-44 secure-element attestation layer. Six of its seven spec targets are SAW
proofs of a C reference against Cryptol models, the other is a ProVerif safety property, and each
has a mutant that must fail. Target 7 covers field values, not lengths, and target 3 leaves both
signature verifiers uninterpreted, so none of the ML-DSA results above are composed into it. Cap-V1
([`cap/`](cap/)) is a capability token for agent delegation whose Rust verifier is checked with Kani
(55 harnesses). The CVE anchor ([`cve-anchor/`](cve-anchor/)) proves a reference decoder written here,
not the affected crate's, against the FIPS 204 hint-decode rule CVE-2026-24850 broke, and the buggy
variant is rejected. The motivation is in [`WHY.md`](WHY.md).

[`external-corpus/`](external-corpus/) runs the non-vacuity checks against the example proofs shipped inside SAW 1.5.1. A specification weakened so it still
admits a state went unflagged at 22 of 27 sites.

The reduce-layer theory was submitted to the Archive of Formal Proofs and rejected on scope; see
[`afp/README.md`](afp/README.md).

## Limits

The verified code is the portable reference C. What ships (AVX2/aarch64 code in OpenSSL, BoringSSL,
AWS-LC, `mldsa-native`) is different code. `mldsa-native` is verified with CBMC and HOL-Light. ePrint
2026/1032 reports a reduction-bound overflow in optimized code that passed test vectors. The C proofs are on `-O0` bitcode, so the compiler
is trusted. Everything is functional correctness; nothing here is about side channels.

## Reproduce

macOS on Apple Silicon; tool versions are pinned in `scripts/setup.sh`.

```bash
./scripts/setup.sh                   # pinned SAW, Cryptol, Isabelle, cryptol-to-isabelle
./scripts/setup_isabelle_cryptol.sh  # AFP + the SAW 'Cryptol' Isabelle session (slow, once)
make verify                          # every gated step; non-zero exit = a proof failed
make saw                             # SAW only, fast
make hqc hqc-avx hqc-isabelle        # HQC: reference and AVX2 vect_mul, field ops, encoders; three parameter sets
make hqc51-decrypt hqc51-final-isabelle  # HQC v5.1.0 decryption and round trip; not in make verify (hqc-5 vect_mul up to 20 GB)
make claim-lint                      # SAW specs have paired mutants (exemptions printed); cited paths exist
```

The full `make verify` took 3 h 20 min in `verify.yml` run 38100891287 on 2026-10-11 (macos-15
runner, Apple clang 17.0.0, manual dispatch); the workflow caches Isabelle heaps, so warm runs are
shorter. `verify.yml` runs on every push that touches `spec/`, `afp/`, `proof/`, `model/`,
`target/`, `scripts/` or the Makefile, so the badge reflects the last such commit. `make ntt-nsw`, `make barrett-solver` and `make ac2` (after `scripts/setup_autocorres2.sh`, which needs a clang >= 15) are out of band; `ntt-nsw` and the bitwuzla rows need Homebrew `gmp` and `mpfr` beside the pinned
bitwuzla (`scripts/setup.sh` says so if they are missing).

## Layout

| Path | What |
|------|------|
| `target/` | Vendored C, pinned (`target/README.md`): PQClean ML-DSA-44 and ML-KEM-512, HQC v5.0.0 (`target/hqc/`), v5.1.0 (`target/hqc-5.1/`) |
| `model/` | Cryptol models |
| `proof/` | SAW scripts (`proof/hqc/` for HQC v5.0.0, generated by `gen_hqc.py`; `proof/hqc51/` for v5.1.0, generated by `gen_hqc51.py` except `gf.saw` and `samp51_<p>.saw`, which are instantiated from `samp51_1.saw`) |
| `spec/` | Isabelle specs and proofs |
| `implementations/` | RustCrypto `ml-dsa` (MIR) |
| `qseal/`, `cap/`, `cve-anchor/` | Protocol, capability and CVE work |
| `docs/` | [Roadmap](docs/ROADMAP.md), [assumptions](docs/ASSUMPTIONS.md), [pipeline](docs/PIPELINE.md), writeups |

## License

Project code: [MIT](LICENSE). The vendored C in `target/` is PQClean/pq-crystals reference code
(CC0) and the HQC reference code (public domain, `target/hqc/LICENSE`); see
[`target/README.md`](target/README.md).
