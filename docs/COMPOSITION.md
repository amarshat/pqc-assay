# Where the proofs stop

The C proofs stop at function boundaries. SAW proves each C function equal to its Cryptol model.
Isabelle proves that a particular composition of those models computes a product in
`R_q = Z_q[X]/(X^256+1)`. That `sign.c` composes the C functions that way, on those buffers, is
proved (`proof/saw/sign_compose.saw`) for key generation, verification, and signing on the loop
schedules listed below, with the callees no proof covers replaced by assumed specs (A-SIGN in
`docs/ASSUMPTIONS.md`). The input ranges are read from the C, except the unpack functions' output ranges, which are
proved (the split rows below). `sign.c` is vendored (2026-10-21); `packing.c`, `rounding.c` and
`fips202.c` are not.

This file lists every hypothesis of the three product theorems and says how each one is
discharged:

- PROVED: by a named theorem or SAW spec;
- split: the row's claim has parts with different labels, given in the row;
- SOURCE: by reading a named line of the C, not proven;
- ASSUMED: taken on trust;
- ARGUED: a reasoned step that is not mechanized.

Line numbers refer to PQClean commit `202a8f9`:
[`sign.c`](https://github.com/PQClean/PQClean/blob/202a8f96315f9ed219387a50f7e40d04af037ea8/crypto_sign/ml-dsa-44/clean/sign.c),
[`packing.c`](https://github.com/PQClean/PQClean/blob/202a8f96315f9ed219387a50f7e40d04af037ea8/crypto_sign/ml-dsa-44/clean/packing.c),
and `target/pqclean/poly.c`, which is that commit's file unchanged.

## The two sides

On the C side, every function called on the product paths below is proved equal to its Cryptol
model on the `-fwrapv` build (`proof/saw/mldsa_ntt.saw`), in the aliasing form its call site uses:
`polyvecl_ntt`, `polyveck_ntt`, `poly_ntt`, `polyvec_matrix_pointwise_montgomery`,
`polyvec{l,k}_pointwise_poly_montgomery`, `polyveck_shiftl`, `polyveck_sub`, `polyveck_reduce`,
`polyvec{l,k}_invntt_tomont`, and everything they call. The loop specs also state that the call
leaves its input buffers unchanged, and mutants claiming a changed input are rejected.

On the model side, the Isabelle theorems are:

- `ntt_mult_ring` (`tier2/convwork/Conv_Bridge.thy`): `invntt(pointwise(ntt a, ntt b)) = a*b`.
- `acc_mult_ring` (`tier2/accwork/Acc_Bridge.thy`): `invntt(preduce(acc u v)) = sum_i f_i * y_i`
  when `v = ntt y`.
- `ver_row_ring` (`tier2/verwork/Ver_Bridge.thy`):
  `invntt(preduce(psub(acc u v, pointwise ch th))) = sum_i f_i * z_i - c * (2^13 * t1)`.

The boundary is between them: whether the C program evaluates those expressions, on those
arguments.

## Key generation: `A*s1` (`acc_mult_ring`)

`sign_compose.saw` proves that `crypto_sign_keypair` writes `MLDSA_Sign::keypair rb` to `pk` and
`sk`, where `rb` is whatever `randombytes` returns. In that model `t1` and `t0` come from
`power2round(caddq(invntt(preduce(acc A (ntt s1))) + s2))`, with `A` expanded from `rho`, `s1` and
`s2` sampled from `rhoprime` with nonces 0 and 4, and `rho`, `rhoprime`, `key` the three slices of
SHAKE256 of `rb` followed by K and L. Five wrong compositions must fail and do.

| Hypothesis | Discharged by |
|---|---|
| `s1hat` is a copy of `s1`, then `v = ntt s1` | PROVED: `sign_compose.saw` |
| the C computes `invntt(preduce(acc u v))` per row | PROVED: `sign_compose.saw`, with each call's own spec PROVED (SAW); ASSUMED that the unverified callees write only their outputs (A-SIGN) |
| `\|s1\| < q` | SOURCE: `rej_eta` writes `2 - t` with `t < 5`, `poly.c:402,406`; sampling not verified |
| `\|A\| < 9q` (the bound is `75423752` = 9q − 1) | SOURCE: `rej_uniform` masks to 23 bits, `poly.c:324` |
| a polynomial `f_i` exists whose NTT is row entry `i` | PROVED: `acc_mult_ring_ex` (via `ntt_int_surj`) |

## Signing

`sign_compose.saw` proves that `crypto_sign_signature` (32-byte message, empty context) writes
`MLDSA_Sign::sig_at sk m rb k` and returns 0, where `rb` is whatever `randombytes` returns and `k`
is the accepted pass of the `goto rej` loop, on five schedules: pass 0 accepted, and pass 0 rejected
at each of the four checks (z norm, `w0 - c*s2` norm, `c*t0` norm, hint count) with pass 1
accepted. Each schedule is an assumption about the model (`accepts`, `rejects_at`); the checks'
specs assert their verdicts from it, so a run with no assumption fails. One pass of the model
(`attempt`) depends only on `sk`, `m`, `rb` and the nonce. The second-pass proofs check that a
rejected pass, whichever check rejects it, leaves what the next pass reads (`mat`, `s1`, `s2`, `t0`
in NTT form, `mu`, `rhoprime`) unchanged and advances the nonce. Schedules with three or more passes
are not proved. Eight wrong compositions fail.

### `A*y` (`acc_mult_ring`)

| Hypothesis | Discharged by |
|---|---|
| `z` is a copy of `y`, then `v = ntt z` | PROVED: `sign_compose.saw` |
| the C computes `invntt(preduce(acc u v))` per row | PROVED: `sign_compose.saw`, with each call's own spec PROVED (SAW); ASSUMED that the unverified callees write only their outputs (A-SIGN) |
| `\|y\| < q` | split: PROVED that `polyz_unpack` outputs lie in `[-(2^17 - 1), 2^17]` for any input bytes (`poly_ranges.saw`); SOURCE that `poly_uniform_gamma1` fills `y` by calling it on SHAKE output (`poly.c:467`) |
| `\|A\| < 9q` | SOURCE: `poly.c:324` |
| `mat` still holds the expanded A on every rejection iteration | PROVED for the second pass of the schedules above (`sign_compose.saw`), given A-SIGN for the unverified calls in between; not proved for later passes |
| `f_i` exists | PROVED: `acc_mult_ring_ex` |

### `c*s1`, `c*s2`, `c*t0` (`ntt_mult_ring`)

| Hypothesis | Discharged by |
|---|---|
| the vector argument is `ntt s` | PROVED: `sign_compose.saw` |
| the challenge argument is `ntt c` | PROVED: `sign_compose.saw` |
| the C computes `invntt(pointwise(.,.))` | PROVED: `sign_compose.saw`, each call's own spec PROVED (SAW); A-SIGN as above |
| `\|c\| < q` | SOURCE: `poly_challenge` writes `1 - 2*(signs & 1)` or copies an earlier coefficient, `poly.c:510-511` |
| `\|s1\|, \|s2\| < q` | split: PROVED that `polyeta_unpack` outputs lie in `[-5, 2]` (`poly_ranges.saw`); SOURCE that `unpack_sk` calls it for `s1` and `s2` (`packing.c:145,150`) |
| `\|t0\| < q` | split: PROVED that `polyt0_unpack` outputs lie in `[-4095, 4096]` (`poly_ranges.saw`); SOURCE that `unpack_sk` calls it (`packing.c:155`) |
| `cp` unchanged across the three calls at `sign.c:159`, `169`, `178` | PROVED: `sign_compose.saw`, given A-SIGN |
| `s1`, `s2`, `t0` (in NTT form) unchanged across rejection iterations | PROVED for the second pass of the schedules above, given A-SIGN; not proved for later passes |

## Verification: `A*z - c*t1*2^13` (`ver_row_ring`)

`sign_compose.saw` proves that `crypto_sign_verify` (messages of 32 bytes, empty context) returns
`MLDSA_Sign::verify` (`model/cryptol/MLDSA_Sign.cry`). In that model the buffer handed to
`polyveck_use_hint` is `caddq(invntt(preduce(psub(acc A v, pointwise ch th))))` with `A` the
output of `polyvec_matrix_expand` on `unpack_pk`'s `rho`, `v = ntt z` for `unpack_sig`'s `z`,
`ch = ntt (poly_challenge c)` for `unpack_sig`'s `c`, and `th = ntt(pshiftl t1)` for `unpack_pk`'s
`t1`. The callees that no proof covers are assumed specs whose outputs are uninterpreted functions
of their inputs (A-SIGN). Seven wrong compositions must fail and do.

| Hypothesis | Discharged by |
|---|---|
| `v = ntt z` | PROVED: `sign_compose.saw` |
| `ch = ntt c` | PROVED: `sign_compose.saw` |
| `th = ntt(pshiftl t1)` | PROVED: `sign_compose.saw` |
| the C computes `invntt(preduce(psub(acc u v, pointwise ch th)))` | PROVED: `sign_compose.saw`, with each call's own spec PROVED (SAW), including the aliasing forms at `sign.c:301` and `303`; ASSUMED that the unverified callees write only their outputs (A-SIGN) |
| `\|z\| < q` | split: PROVED that `polyz_unpack` outputs lie in `[-(2^17 - 1), 2^17]` (`poly_ranges.saw`); SOURCE that `unpack_sig` calls it (`packing.c:227`); `chknorm` at `sign.c:274` narrows it further |
| `\|c\| < q` | SOURCE: `poly.c:510-511` |
| `0 <= t1 <= 1023` | split: PROVED that `polyt1_unpack` outputs lie in `[0, 1023]` (`poly_ranges.saw`); SOURCE that `unpack_pk` calls it (`packing.c:51`) |
| `\|A\| < 9q` | SOURCE: `poly.c:324` |
| `f_i` exists | PROVED for the same `u` by `acc_mult_ring_ex`; not restated as an existential form of `ver_row_ring` |

## HQC v5.1.0

The HQC v5.1.0 round trip (`Inst51_Close.rt51_inst_hqc1/3/5`) has its own ledger in
`docs/ASSUMPTIONS.md` (A-HQC51-CODE, "Composed by hand"). Composition proved by a tool: `roundtrip51`
runs the vendored keygen, encryption and decryption in sequence and SAW proves it equal to the lifted
round-trip model; the encoder's codeword property and the byte lemma are Isabelle theorems; and the
Isabelle conclusion is the SAW postcondition's term, because both use the named instantiations of
`Inst51.cry` (`dec51_<p>`, `cw51_<p>`, `enc51_<p>`; the size coercions Cryptol does by normalising
types sit inside the lifted definitions, and `Inst51_Close` unfolds them). Composition matched by
reading: the vendored `compute_error_locator_polynomial` is entered with `bm_spec`
after two proofs in the same `decrypt51_<p>.saw` run on the same bitcode, that it writes what the split
form writes (`bm_equiv51`) and that the split form meets `bm_spec`; SAW has no rule that composes them.
The SAW postcondition has the SHAKE256 terms where the Isabelle conclusion has universally quantified
vectors; that the one is an instance of the other is checked by reading. (Until 2026-12-10 the SAW and Isabelle terms differed by identity `coerce_seq_len` coercions,
matched by reading; `Inst51` removed that step.)

## Trusted links under every row

- The Cryptol-to-Isabelle step: `cryptol-to-isabelle` is trusted. `make lift-check` regenerates the
  lifted theory and diffs it against the committed one, which is a check, not a proof.
- The code generator: `ntt_mult_ring`, `acc_mult_ring` and `ver_row_ring` depend on Isabelle's
  `by eval` oracle (OF-4 in `docs/ASSUMPTIONS.md`). The oracle gates in `Acc_Bridge.thy` and
  `Ver_Bridge.thy` fail the build if they pick up any other oracle. `acc_mult_ring_ex` is not in
  that gate; it is proved from `acc_mult_ring` and `ntt_int_surj`, so it carries the same oracle.

## Across the build boundary

The rows above are about the `-fwrapv` build. Carrying them to a normal build has these parts:

- No signed overflow on the default bitcode, polynomial layer: PROVED (`poly_nsw.saw`, in
  `make verify`), given pointwise operands within 9q. That bound is PROVED for transform outputs
  (`ntt_out_bounded`, about the models) and SOURCE for A (`poly.c:324`).
- No signed overflow on the default bitcode, forward NTT: PROVED once (`ntt_nsw.saw`, 12.5 h,
  2026-07-10, out of band, no paired mutant).
- No signed overflow in `invntt_tomont` and the `poly_ntt` / `poly_invntt_tomont` wrappers: ARGUED
  from the `-fwrapv` proofs and the Isabelle bounds.
- `poly_shiftl` has no signed-shift UB: ARGUED from the `t1` range above. Clang emits a plain `shl`,
  so SAW cannot see this kind of UB on either build.
- The two builds are the same program apart from `nsw` and `inbounds` flags: CHECKED by a script
  (`scripts/check_wrapv_diff.sh`), not proved.
- The compiler is correct: ASSUMED.

## Making the boundary smaller

The SOURCE rows are of two kinds:

- Call order and argument flow (`v = ntt y`, which buffer goes where, nothing else touches `mat`):
  done (`sign_compose.saw`, SAW on the vendored `sign.c` with the existing specs as overrides).
  For signing, on the five schedules above; covering every number of passes needs a loop
  invariant, which SAW does not take for a `goto` loop inside one function.
- Input ranges: the unpack functions are done (`proof/saw/poly_ranges.saw`, in `make saw`, on
  the default bitcode, with mutants one tighter at each end that must fail). The samplers are not:
  `rej_uniform` (A) and `rej_eta` (keygen `s1`, `s2`) write at a data-dependent index, and a
  one-call spec did not finish in z3 or yices within 5 to 9 minutes (measurements in the script
  header); `poly_challenge` has a rejection loop with no fixed bound.
