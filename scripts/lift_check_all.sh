#!/usr/bin/env bash
# Composition-soundness gate for EVERY cryptol-to-isabelle lift in the tree.
#
# The chain C == Cryptol (SAW) composed with model == spec (Isabelle) is only sound if the Isabelle
# theory the proofs reason about really is the lift of the Cryptol model SAW checked the C against.
# scripts/lift_check.sh enforced that for MLDSA_NTT and lift_check_barrett.sh for the Barrett lift,
# which left two lifts ungated: the ML-KEM model and the FIPS-204 reference transcription. Both were
# in sync when this script was written, so the gap was latent rather than live, but "currently in
# sync" is not a check.
#
# Adding a lift without adding it here is itself an error: the manifest is compared against every
# theory in the tree that cryptol-to-isabelle could have produced.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$(pwd)"
export PATH="$ROOT/.tools/bin:$PATH"
# The additive-FFT models import GF2X and AVXK from the HQC model directory.
export CRYPTOLPATH="$ROOT/model/cryptol/hqc"

# committed_theory <TAB> cryptol_source <TAB> generated_name (optional, when the commit renames it)
# Barrett_Lift is the one rename: cryptol-to-isabelle emits barrett_bridge.thy, and the committed
# copy is renamed to dodge a clash on macOS's case-insensitive filesystem. The theory-name line is
# the only sanctioned edit, and it is normalized before comparing.
MANIFEST="
spec/isabelle/MLDSA_NTT.thy	model/cryptol/MLDSA_NTT.cry
spec/isabelle/kem/MLKEM_NTT.thy	model/cryptol/MLKEM_NTT.cry
spec/isabelle/tier2/fips204_ntt_lift.thy	implementations/rustcrypto-ml-dsa/proof/ntt/fips204_ntt_lift.cry
spec/isabelle/tier2/barrett/Barrett_Lift.thy	implementations/rustcrypto-ml-dsa/proof/ntt/barrett_bridge.cry	barrett_bridge.thy
spec/isabelle/hqc/GF2X.thy	model/cryptol/hqc/GF2X.cry
spec/isabelle/hqc/Fold.thy	model/cryptol/hqc/Fold.cry
spec/isabelle/hqc/KM1.thy	model/cryptol/hqc/KM1.cry
spec/isabelle/hqc/KM3.thy	model/cryptol/hqc/KM3.cry
spec/isabelle/hqc/KM5.thy	model/cryptol/hqc/KM5.cry
spec/isabelle/hqc/Toom.thy	model/cryptol/hqc/Toom.cry
spec/isabelle/hqc/AVXK.thy	model/cryptol/hqc/AVXK.cry
spec/isabelle/hqc/AVX1.thy	model/cryptol/hqc/AVX1.cry
spec/isabelle/hqc/AVX3.thy	model/cryptol/hqc/AVX3.cry
spec/isabelle/hqc/AVX5.thy	model/cryptol/hqc/AVX5.cry
spec/isabelle/hqc/Toom5.thy	model/cryptol/hqc/Toom5.cry
spec/isabelle/hqc/FFTRef.thy	model/cryptol/hqc-fft/FFTRef.cry
spec/isabelle/hqc/FFTEnc.thy	model/cryptol/hqc-fft/FFTEnc.cry
spec/isabelle/hqc/FFTBC.thy	model/cryptol/hqc-fft/FFTBC.cry
spec/isabelle/hqc/FFTTop.thy	model/cryptol/hqc-fft/FFTTop.cry
spec/isabelle/hqc/FFTTop3.thy	model/cryptol/hqc-fft/FFTTop3.cry
spec/isabelle/hqc/FFTTop5.thy	model/cryptol/hqc-fft/FFTTop5.cry
spec/isabelle/hqc/FFTWire.thy	model/cryptol/hqc-fft/FFTWire.cry
spec/isabelle/hqc-rm/RM.thy	model/cryptol/hqc/RM.cry
spec/isabelle/hqc-rm/RMDec.thy	model/cryptol/hqc/RMDec.cry
spec/isabelle/hqc-rm/RM51.thy	model/cryptol/hqc51/RM51.cry
spec/isabelle/hqc-rs51/GF256B.thy	model/cryptol/hqc51/GF256B.cry
spec/isabelle/hqc-rs51/RS51.thy	model/cryptol/hqc51/RS51.cry
spec/isabelle/hqc-rs51/RSDec51.thy	model/cryptol/hqc51/RSDec51.cry
spec/isabelle/hqc-rs51/Dec51M.thy	model/cryptol/hqc51/Dec51M.cry
spec/isabelle/hqc-rs51/RSEnc51.thy	model/cryptol/hqc51/RSEnc51.cry
spec/isabelle/hqc-final/Inst51.thy	model/cryptol/hqc51/Inst51.cry
spec/isabelle/hqc-final/Goal51.thy	model/cryptol/hqc51/Goal51.cry
"

TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
rc=0

while IFS=$'\t' read -r thy cry genname; do
  [ -z "$thy" ] && continue
  if [ ! -f "$thy" ]; then echo "!! manifest names a missing theory: $thy" >&2; rc=1; continue; fi
  if [ ! -f "$cry" ]; then echo "!! manifest names a missing Cryptol source: $cry" >&2; rc=1; continue; fi
  d="$TMP/$(basename "$thy" .thy)"; mkdir -p "$d"
  if ! cryptol-to-isabelle -s "$cry" -d "$d" --cryptol-path "$(dirname "$cry")" --all-modules >/dev/null 2>&1; then
    echo "!! cryptol-to-isabelle failed on $cry" >&2; rc=1; continue
  fi
  gen="$d/${genname:-$(basename "$thy")}"
  if [ ! -f "$gen" ]; then echo "!! $cry did not produce $(basename "$thy")" >&2; rc=1; continue; fi
  if [ -n "${genname:-}" ]; then
    # normalize the one sanctioned edit: the theory-name line
    want="$(basename "$thy" .thy)"; have="$(basename "$genname" .thy)"
    sed "1s/^theory \"$have\"$/theory $want/" "$gen" > "$gen.norm" && gen="$gen.norm"
  fi
  # The second sanctioned edit: a lift that imports theories from several Isabelle sessions (Inst51:
  # RM51 from HQC_RM, RSDec51 and RSEnc51 from HQC_RS51; Goal51: KM<p> from HQC) must name them
  # session-qualified, which cryptol-to-isabelle does not emit. Only HQC and HQC_* qualifiers on the
  # imports line (line 2) are removed
  # before comparing; every other byte must match.
  cmp="$d/committed.thy"
  sed -E '2s/(^| )HQC(_[A-Z0-9_]+)?\./\1/g' "$thy" > "$cmp"
  if diff -q "$cmp" "$gen" >/dev/null; then
    printf '  %-46s == lift(%s)\n' "$thy" "$cry"
  else
    echo "!! OUT OF SYNC: $thy != cryptol-to-isabelle($cry)" >&2
    diff -u "$cmp" "$gen" | head -20 >&2
    rc=1
  fi
done <<< "$MANIFEST"

# Any lifted theory not in the manifest is an ungated lift.
listed="$(awk -F'\t' 'NF{print $1}' <<< "$MANIFEST" | sort)"
found="$(grep -rl 'cryptol_definition' spec/isabelle --include='*.thy' 2>/dev/null | sort || true)"
missing="$(comm -13 <(echo "$listed") <(echo "$found") || true)"
if [ -n "$missing" ]; then
  echo "!! these theories contain cryptol_definition but are not in the manifest, so they are ungated:" >&2
  echo "$missing" | sed 's/^/     /' >&2
  rc=1
fi

[ "$rc" -eq 0 ] && echo ">> lift-check-all OK: every lifted theory matches its Cryptol source"
exit $rc
