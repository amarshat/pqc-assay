#!/usr/bin/env python3
"""The SAW runs on one composed unit must have loaded the same bitcode: vmul51_<p>.saw proves vect_mul,
decrypt51/encrypt51/keygen51/roundtrip51_<p>.saw assume specs proved in the others, and samp51_<p>.saw
proves the sampler bounds on the same unit. Each log records the SHA-256 of the bitcode it loaded
(scripts/run_saw_logged.sh); this checks they agree per set.

Usage: hqc51_hash_check.py [--disk] [RUN ...]
  RUN ...  the runs to compare (default: all six).
  --disk   also require the hash of build/hqc51/decrypt51_<p>.bc, as it is now, to equal the logged one.
The bitcode is compiled with -g, so its hash includes the checkout directory: a rebuild in another
directory has a different hash. The check therefore compares the logs of one build with each other (and,
with --disk, with the bitcode on disk), never with hashes recorded on another machine.
Exit 0 iff every set has exactly one hash across the compared logs (and the disk file)."""
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALL = ['vmul51', 'decrypt51', 'encrypt51', 'keygen51', 'roundtrip51', 'samp51']
args = sys.argv[1:]
disk = '--disk' in args
runs = [a for a in args if a != '--disk'] or ALL
unknown = [r for r in runs if r not in ALL]
if unknown:
    sys.exit(f'unknown run(s): {unknown}')
bad = 0
for p in (1, 3, 5):
    hashes = {}
    for r in runs:
        log = os.path.join(ROOT, 'proof/hqc51/logs', f'{r}_{p}.log')
        m = re.search(r'^BITCODE \S+ sha256 ([0-9a-f]{64})', open(log, errors='replace').read(), re.M)
        hashes[r] = m.group(1) if m else None
    if disk:
        bc = os.path.join(ROOT, 'build/hqc51', f'decrypt51_{p}.bc')
        hashes['disk'] = hashlib.sha256(open(bc, 'rb').read()).hexdigest() if os.path.exists(bc) else None
    ok = None not in hashes.values() and len(set(hashes.values())) == 1
    print(('OK   ' if ok else 'FAIL ') + f'hqc-{p}: ' + ', '.join(f'{r} {(h or "none")[:12]}' for r, h in hashes.items()))
    bad += not ok
sys.exit(1 if bad else 0)
