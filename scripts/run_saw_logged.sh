#!/usr/bin/env bash
# Run one SAW script and keep the evidence: proof/<dir>/logs/<script>.log records the SHA-256 of the
# bitcode the script loads (every llvm_load_module), the Cryptol models on CRYPTOLPATH, the SAW version and the full output, then scripts/saw_evidence.py checks
# that every `fails` line was rejected with a counterexample. Runs that use another run's result
# (decrypt51 assumes the vect_mul spec vmul51 proves) can be matched by the bitcode hash in both logs.
#
# Usage: scripts/run_saw_logged.sh proof/hqc51/decrypt51_1.saw [CRYPTOLPATH]
# If ~/Documents/assay-private/tools/saw-guard.sh exists it is used (20 GB cap, one job at a time).
set -uo pipefail
cd "$(dirname "$0")/.."
ROOT="$(pwd)"
script="$1"
cpath="${2:-$ROOT/model/cryptol/hqc51:$ROOT/model/cryptol/hqc}"
dir="$(dirname "$script")"; name="$(basename "$script" .saw)"
mkdir -p "$dir/logs"
log="$dir/logs/$name.log"
bc_rel="$(sed -n 's/^m <- llvm_load_module "\(.*\)";/\1/p' "$script" | head -1)"
bc="$(cd "$dir" && cd "$(dirname "$bc_rel")" && pwd)/$(basename "$bc_rel")"
{
  echo "SCRIPT $script sha256 $(shasum -a 256 "$script" | cut -d' ' -f1)"
  echo "BITCODE $bc_rel sha256 $(shasum -a 256 "$bc" | cut -d' ' -f1)"
  sed -n 's/^.*<- llvm_load_module "\(.*\)";/\1/p' "$script" | tail -n +2 | while read -r o; do
    echo "BITCODE $o sha256 $(cd "$dir" && shasum -a 256 "$o" | cut -d' ' -f1)"; done
  echo "CRYPTOLPATH ${cpath//$ROOT/\$ROOT}"
  echo "MODELS sha256 $(IFS=:; for d in $cpath; do (cd "$d" && shasum -a 256 *.cry); done | LC_ALL=C sort -k2 | shasum -a 256 | cut -d' ' -f1) (sorted shasum list of every .cry on CRYPTOLPATH)"
  echo "SAW $("$ROOT/.tools/bin/saw" --version 2>&1 | head -1)"
  echo "DATE $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "COMPILER $(python3 -c 'import re,sys; m=re.search(rb"(?:Apple |Homebrew )?clang version [0-9.]+", open(sys.argv[1],"rb").read()); print(m.group().decode() if m else "unknown")' "$bc")"
  echo "HOST $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m)"
} > "$log"
guard="$HOME/Documents/assay-private/tools/saw-guard.sh"
if [ -x "$guard" ]; then run=("$guard" -m 20); else run=(); fi
t0=$(date +%s)
(cd "$dir" && CRYPTOLPATH="$cpath" /usr/bin/time -l ${run[@]+"${run[@]}"} "$ROOT/.tools/bin/saw" -v 3 "$(basename "$script")") >> "$log" 2>&1
rc=$?
echo "WALL $(( $(date +%s) - t0 )) s" >> "$log"
pk=$(sed -n 's/^ *\([0-9][0-9]*\)  maximum resident set size$/\1/p' "$log" | tail -1)
[ -n "$pk" ] && echo "PEAK_RSS $pk bytes (/usr/bin/time -l)" >> "$log"
echo "saw exit $rc" >> "$log"
[ "$rc" -eq 0 ] || { echo "FAILED: $script (exit $rc), see $log"; exit 1; }
python3 scripts/saw_evidence.py "$script" "$log"
