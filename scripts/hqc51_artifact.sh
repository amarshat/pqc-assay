#!/usr/bin/env bash
# Build dist/hqc51-artifact/: the HQC v5.1.0 decoding and decryption part of this repository, for
# double-blind review.
#
# Contents: the vendored HQC C (target/hqc-5.1, and target/hqc for the v5.0.0 multiplier whose Isabelle
# theorems are reused), the Cryptol models (model/cryptol/hqc, hqc51), the SAW scripts, logs and
# generator (proof/hqc, proof/hqc51), the seven Isabelle sessions HQC, HQC_RM, HQC_DEC, HQC_GF8, HQC_RS,
# HQC_RS51, HQC_FINAL, the scripts those targets call, a Makefile cut down to the hqc51 targets, the
# A-HQC51-CODE section of docs/ASSUMPTIONS.md, and an anonymous README. Nothing else from the tree.
# The last step greps the result for author-identifying strings and fails if any remain.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=dist/hqc51-artifact
rm -rf "$OUT"; mkdir -p "$OUT"

git archive HEAD LICENSE target/hqc target/hqc-5.1 target/README.md model/cryptol/hqc model/cryptol/hqc51 model/cryptol/hqc-fft \
  proof/hqc proof/hqc51 \
  spec/isabelle/hqc spec/isabelle/hqc-rm spec/isabelle/hqc-dec spec/isabelle/hqc-gf8 spec/isabelle/hqc-rs \
  spec/isabelle/hqc-rs51 spec/isabelle/hqc-final \
  scripts/setup.sh scripts/setup_isabelle_cryptol.sh scripts/run_saw_logged.sh scripts/saw_evidence.py \
  scripts/isabelle_gate_negtest.py scripts/isabelle_join_gate_negtest.py scripts/hqc51_hash_check.py scripts/hqc51_spec_conformance.py \
  scripts/hqc51_goal_check.py scripts/hqc51_bm_join_check.py scripts/hqc51_support1_check.py \
  scripts/lift_check_all.sh scripts/check_target_identity.sh \
  | tar -x -C "$OUT"

python3 - "$OUT" <<'PY'
import os, re, sys
out = sys.argv[1]

# Makefile: the tool variables, AVX_CLANG and DEC_CC, and every hqc51-* rule with its ## comment.
src = open('Makefile').read().split('\n')
head = ['# HQC v5.1.0 decoding and decryption: reproduction targets (cut from the full Makefile).',
        '# Run scripts/setup.sh first; it installs the pinned toolchain into .tools/.', '']
keep_var = re.compile(r'^(TOOLS_BIN|export PATH|SAW|CRYPTOL|ISABELLE|CLANG|AVX_CLANG|DEC_CC)\b')
body, i, rules = [], 0, []
while i < len(src):
    l = src[i]
    if keep_var.match(l):
        head.append(l)
    m = re.match(r'^(hqc51-[\w-]+):', l)
    if m:
        j = i
        while j > 0 and src[j - 1].startswith('##'):
            j -= 1
        k = i + 1
        while k < len(src) and (src[k].startswith('\t') or src[k].startswith('#!')):
            k += 1
        body += src[j:k] + ['']
        rules.append(m.group(1))
        i = k
        continue
    i += 1
open(f'{out}/Makefile', 'w').write('\n'.join(head + ['', '.PHONY: ' + ' '.join(rules), ''] + body))

# ASSUMPTIONS: only the A-HQC51-CODE section.
a = open('docs/ASSUMPTIONS.md').read()
s = a.index('## A-HQC51-CODE')
e = a.find('\n## ', s + 3)
import os
os.makedirs(f'{out}/docs', exist_ok=True)
open(f'{out}/docs/ASSUMPTIONS.md', 'w').write('# Assumptions (HQC v5.1.0 part)\n\n' + a[s:e if e > 0 else len(a)].rstrip() + '\n')

open(f'{out}/README.md', 'w').write('''# HQC v5.1.0 decoding and decryption: artifact

Machine-checked correctness of the decryption of the HQC v5.1.0 reference C, conditional on the
Reed-Muller stage decoding at most t blocks wrongly: SAW proves the C (LLVM bitcode) equal to Cryptol
models, and Isabelle/HOL proves the models correct, including the Berlekamp-Massey iteration
as the C runs it (over any field) and Forney's formula (characteristic 2).

Setup: `scripts/setup.sh` (pinned SAW 1.5.1, Isabelle2025-2, the solvers), then
`scripts/setup_isabelle_cryptol.sh` (the pinned AFP snapshot and the Cryptol support sessions). The x86_64 rows need macOS with Xcode and Homebrew `llvm@22` (`AVX_CLANG`).

Targets (see the comments in the Makefile):

    make hqc51-gf hqc51-spec hqc51-rsdec hqc51-rmdec hqc51-codedec hqc51-bmeq   # SAW, arm64 rows
    make hqc51-decrypt          # multiplier, decryption, encryption, keygen, round trip (x86_64 unit)
    make hqc51-samp             # after hqc51-decrypt: the samplers leave no bits at or above n
    make hqc51-final-isabelle   # the Isabelle sessions and their gates
    make hqc51-gate-negtest     # planted proof holes and a planted axiom must fail the gates
    make hqc51-join-negtest     # three plants that keep the proofs valid must fail the join gate
    make hqc51-mutants          # seeded bugs in reed_solomon.c must be rejected
    make hqc51-witness          # evaluation, not proof: both hypotheses on 30,000 reference-C runs
    make lift-check             # every lifted theory is the translator's output
    scripts/check_target_identity.sh   # SHA-256 of the vendored C

Logs of the runs reported in the paper are in proof/hqc51/logs, spec/isabelle/hqc-final/logs and
proof/hqc51/mutants/results.log. What is proved, assumed and tested: docs/ASSUMPTIONS.md.
''')
# Lift manifest and target identity: keep only lines whose files ship here.
p = f'{out}/scripts/lift_check_all.sh'; s = open(p).read()
def keep(l):
    parts = l.split('\t')
    return len(parts) >= 2 and all(os.path.exists(os.path.join(out, q)) for q in parts[:2])
s = re.sub(r'MANIFEST="\n(.*?)\n"', lambda m: 'MANIFEST="\n' + '\n'.join(l for l in m.group(1).split('\n') if keep(l)) + '\n"', s, flags=re.S)
open(p, 'w').write(s)
p = f'{out}/scripts/check_target_identity.sh'; s = open(p).read()
s = re.sub(r'EXPECTED="\n(.*?)\n"', lambda m: 'EXPECTED="\n' + '\n'.join(l for l in m.group(1).split('\n') if ' target/hqc/' in l or ' target/hqc-5.1/' in l) + '\n"', s, flags=re.S)
s = '\n'.join(l for l in s.split('\n') if 'pq-crystals' not in l and 'PQCLEAN' not in l)
open(p, 'w').write(s)
# target/README.md: the two HQC sections this export ships.
t = open('target/README.md').read()
secs = []
for h in ('## HQC target (vendored', '## HQC v5.1.0'):
    i = t.index(h); j = t.find('\n## ', i + 1); secs.append(t[i:] if j < 0 else t[i:j])
open(f'{out}/target/README.md', 'w').write('# Vendored targets\n\n' + '\n'.join(x.rstrip() + '\n' for x in secs))
# LICENSE: spec/README.md is not shipped.
p = f'{out}/LICENSE'; s = open(p).read()
s = s.replace('See target/README.md and spec/README.md.', 'See target/README.md.'); open(p, 'w').write(s)
# setup.sh: a pointer to a part of the full repository that is not shipped.
p = f'{out}/scripts/setup.sh'; s = open(p).read()
s = s.replace(' See qseal/proof/proverif/README.md.', ''); open(p, 'w').write(s)
# Makefile: the lift check.
open(f'{out}/Makefile', 'a').write('\n## lift-check: every committed lifted theory equals cryptol-to-isabelle of its Cryptol source.\nlift-check:\n\tscripts/lift_check_all.sh\n')

# run_saw_logged.sh: the memory guard is a private script; in the artifact it is an optional variable.
p = f'{out}/scripts/run_saw_logged.sh'; s = open(p).read()
s = s.replace('# If ~/Documents/assay-private/tools/saw-guard.sh exists it is used (20 GB cap, one job at a time).',
              '# If SAW_GUARD names an executable wrapper (for example a memory cap), SAW runs under it.')
s = s.replace('guard="$HOME/Documents/assay-private/tools/saw-guard.sh"', 'guard="${SAW_GUARD:-}"')
s = s.replace('if [ -x "$guard" ]; then run=("$guard" -m 20); else run=(); fi',
              'if [ -n "$guard" ] && [ -x "$guard" ]; then run=("$guard" -m 20); else run=(); fi')
assert 'assay' not in s, 'guard path left'
open(p, 'w').write(s)
PY

# Log headers name commits of the full repository (searchable) and the build host: redact them.
find "$OUT/proof" -type f \( -name '*.log' -o -name SUMMARY \) -print0 | xargs -0 perl -pi -e \
  's/\btree (at )?[0-9a-f]{7,40}( plus [0-9a-f]{7,40}( \([^)]*\))?)?( fresh clone)?/tree at a redacted commit/g; s/ on [A-Za-z0-9-]*-Mac-mini\b/ on the build host/g'

# Scrub: nothing author-identifying may remain ("hadamard" contains 'amar', so match whole words).
if /usr/bin/grep -rIl -i -E 'akshat|amarshat|\bamar\b|amars|mac-mini|/Users/|assay|mpsc\.io|zenodo|qseal|ePrint draft|foolscap|tree (at )?[0-9a-f]{7}|plus [0-9a-f]{7}' "$OUT"; then
  echo "SCRUB FAILED: identifying strings above"; exit 1
fi
echo "OK: $OUT ($(find "$OUT" -type f | wc -l | tr -d ' ') files)"
