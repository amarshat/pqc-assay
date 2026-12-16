#!/usr/bin/env python3
"""The SAW runs on one composed unit must have loaded the same bitcode: vmul51_<p>.saw proves vect_mul,
and decrypt51/encrypt51/keygen51/roundtrip51_<p>.saw assume specs proved in the others. Each log records
the SHA-256 of the bitcode it loaded (scripts/run_saw_logged.sh); this checks they agree per set.
Exit 0 iff every set has exactly one hash across its logs."""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUNS = ['vmul51', 'decrypt51', 'encrypt51', 'keygen51', 'roundtrip51', 'samp51']
bad = 0
for p in (1, 3, 5):
    hashes = {}
    for r in RUNS:
        log = os.path.join(ROOT, 'proof/hqc51/logs', f'{r}_{p}.log')
        m = re.search(r'^BITCODE \S+ sha256 ([0-9a-f]{64})', open(log, errors='replace').read(), re.M)
        hashes[r] = m.group(1) if m else None
    ok = None not in hashes.values() and len(set(hashes.values())) == 1
    print(('OK   ' if ok else 'FAIL ') + f'hqc-{p}: ' + ', '.join(f'{r} {(h or "none")[:12]}' for r, h in hashes.items()))
    bad += not ok
sys.exit(1 if bad else 0)
