#!/usr/bin/env bash
# Reproduce the simulation numbers of the paper (Section 2): 20000 ciphertexts per set, seed 1.
# Writes proof/hqc51/sim/results.log. Not part of any proof.
set -euo pipefail
cd "$(dirname "$0")"
cc -O2 -o noise_sim noise_sim.c
{ echo "DATE $(date -u +%Y-%m-%dT%H:%M:%SZ) cmd: ./noise_sim <p> 20000 1"; for p in 1 3 5; do ./noise_sim $p 20000 1; done; } | tee results.log
rm -f noise_sim
