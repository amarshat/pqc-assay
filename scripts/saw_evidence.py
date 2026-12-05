#!/usr/bin/env python3
"""Check a SAW log against its script: every `fails (...)` line of the script must have been rejected
with a counterexample, each exactly once, and nothing else may have failed.

SAW prints a mutant's counterexample, then "== Anticipated failure message ==", then a stack trace
(for prove_print on a Cryptol property the counterexample comes after the trace, as "Invalid: [...]")
whose last frame is the script line ("<script>:<line>:<col>-... (at top level)"). For each such
marker this script requires a counterexample between it and the previous marker and a top-level
frame on a line of the script that starts with `fails (`. A `fails` that passes because of a type
error or a missing name would print no counterexample and is reported.

Usage: saw_evidence.py SCRIPT.saw LOG
Exit 0 iff every `fails` line is covered once, with a counterexample, and the log reports exit 0.
"""
import re
import sys


def main():
    script, log = sys.argv[1], sys.argv[2]
    lines = open(script).read().split('\n')
    fails_lines = {i + 1 for i, l in enumerate(lines) if l.startswith('fails (')}
    text = open(log, errors='replace').read()
    name = script.split('/')[-1]
    marker = '== Anticipated failure message =='
    parts = text.split(marker)
    errors = []
    seen = []
    for k in range(1, len(parts)):
        before, after = parts[k - 1], parts[k]
        cex_llvm = '----------Counterexample----------' in before[before.rfind('Proof failed.') if k > 1 else 0:]
        # prove_print on a Cryptol property reports its counterexample after the trace: "Invalid: [x = ...]".
        cex_prove = '(builtin) in prove_print' in after[:2000] and re.search(r'^Invalid: \[', after, re.M) is not None
        if not (cex_llvm or cex_prove):
            errors.append(f'failure {k}: no counterexample for this failure')
        m = re.search(re.escape(name) + r':(\d+):\d+-\d+:\d+ \(at top level\)', after[:2000])
        if not m:
            errors.append(f'failure {k}: no top-level frame in {name}')
            continue
        ln = int(m.group(1))
        if ln not in fails_lines:
            errors.append(f'failure {k}: top-level line {ln} is not a `fails (` line')
        seen.append(ln)
    dup = sorted({l for l in seen if seen.count(l) > 1})
    missing = sorted(fails_lines - set(seen))
    if dup:
        errors.append(f'fails lines reported more than once: {dup}')
    if missing:
        errors.append(f'fails lines with no recorded rejection: {missing}')
    if not re.search(r'(saw exit 0|saw-guard: exit 0)', text):
        errors.append('log does not record exit 0')
    if errors:
        print(f'EVIDENCE FAIL {name}:')
        for e in errors:
            print('  ' + e)
        return 1
    print(f'EVIDENCE OK {name}: {len(fails_lines)} of {len(fails_lines)} mutants rejected with a counterexample at their own `fails` line')
    return 0


if __name__ == '__main__':
    sys.exit(main())
