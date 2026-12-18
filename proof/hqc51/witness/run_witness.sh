#!/bin/sh
# Build witness51.c against the vendored HQC v5.1.0 sources (with upstream symmetric.c and fips202.c)
# per parameter set (x86-64, clang 22, -O2) and run it. Output: results.log. Usage: run_witness.sh [runs per set, default 1000]
set -e
cd "$(dirname "$0")"
T=../../../target/hqc-5.1
CC=${CC:-"/opt/homebrew/opt/llvm@22/bin/clang --target=x86_64-apple-darwin -isysroot $(xcrun --show-sdk-path)"}
# The vendored headers include x86 intrinsics: build for x86-64 (the target of the proof bitcode) and,
# on an arm64 Mac, run under Rosetta.
RUN=""; [ "$(uname -m)" = arm64 ] && RUN="arch -x86_64"
RUNS=${1:-1000}
: > results.log
for p in 1 3 5; do
  $CC -O2 -w -I$T/hqc-$p -I$T/kem -I$T/code -o witness51_$p witness51.c \
    $T/kem/hqc.c $T/kem/vector.c $T/kem/parsing.c $T/kem/symmetric.c $T/kem/fips202.c $T/kem/crypto_memset.c \
    $T/code/code.c $T/code/reed_muller.c $T/code/reed_solomon.c $T/code/gf.c $T/code/gf2x.c
  echo "== hqc-$p" | tee -a results.log
  st=0; $RUN ./witness51_$p "$RUNS" > out_$p.txt || st=$?
  tee -a results.log < out_$p.txt; rm -f out_$p.txt
  [ "$st" = 0 ] || { echo "FAILED: hqc-$p witness run (exit $st)"; exit 1; }
done
