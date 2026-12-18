#!/usr/bin/env python3
"""Negative tests for the HQC v5.1.0 Isabelle gates (RS51_Gate, Final_Gate).

For each case, copy the session directories to a temporary tree, replace one lemma's proof by `sorry`
under a local `declare [[quick_and_dirty]]` (never the global -o quick_and_dirty: the record, fun and
datatype packages skip their own proofs under it, so every theorem using them would show a hole with
nothing planted), build, and require the build to fail with an ORACLE GATE message naming the expected
theorem. The control (the same copy with nothing planted) must build. Nothing in the tree is changed.

Usage: scripts/isabelle_gate_negtest.py     (exit 0 iff the control passes and every plant is caught)
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ISABELLE = os.path.join(ROOT, '.tools/bin/isabelle')
DIRS = ['hqc', 'hqc-rm', 'hqc-dec', 'hqc-gf8', 'hqc-rs', 'hqc-rs51', 'hqc-final']
COPY = ['hqc-rs', 'hqc-rs51', 'hqc-final']          # rebuilt from the copy; the others come from the heaps

# (session dir, theory file, lemma name, session to build, theorem the gate must name)
CASES = [
    ('hqc-rs51', 'GF8_Pow.thy', 'alpha_255', 'HQC_RS51', 'GF8_Pow.alpha_255'),
    ('hqc-rs51', 'BM_Step.thy', 'sel_off', 'HQC_RS51', 'BM_Step.step_rel'),
    ('hqc-rs51', 'RSDec51_Correct.thy', 'gf8_add_self', 'HQC_RS51', 'RSDec51_Correct.rsDecode51'),
    ('hqc-rs51', 'RMNoise.thy', 'rbitL_blk', 'HQC_RS51', 'RMNoise.bad51_noise'),
    ('hqc-final', 'Noise51.thy', 'decode51_sym', 'HQC_FINAL', 'Noise51.decode51_sym'),
    ('hqc-final', 'Noise51.thy', 'Pl_mod_small', 'HQC_FINAL', 'Noise51.decrypt51_hqc1'),
    ('hqc-final', 'PKE51.thy', 'Pl_lt_n', 'HQC_FINAL', 'PKE51.pke51_hqc1'),
    ('hqc-final', 'PKE51.thy', 'kg51_hqc3', 'HQC_FINAL', 'PKE51.kg51_hqc3(1)'),
    ('hqc-rs51', 'RSEnc51_Correct.thy', 'g1_roots', 'HQC_RS51', 'RSEnc51_Correct.rsEnc51_hqc1'),
    ('hqc-final', 'Ser51.thy', 'ser277', 'HQC_FINAL', 'Ser51.ser277'),
    ('hqc-final', 'Inst51_Close.thy', 'dec1', 'HQC_FINAL', 'Inst51_Close.rt51_inst_hqc1'),
    ('hqc-rs', 'RS_BM.thy', 'bm_inv_run', 'HQC_RS', 'RS_BM.bm_correct'),
    ('hqc-final', 'Inst51_Nonvac.thy', 'bw_zero', 'HQC_FINAL', 'Inst51_Nonvac.rt51_inst_zero_hqc1'),
    ('hqc-final', 'Samp51.thy', 'hi_deg', 'HQC_FINAL', 'Samp51.rt51_samp_hqc1'),
    ('hqc-final', 'Goal51_Close.thy', 'rt51_goal_hqc1', 'HQC_FINAL', 'Goal51_Close.rt51_goal_hqc1'),
]

TOP = re.compile(r'^(lemma|theorem|corollary|definition|text|end|context|declare|lemmas|fun|primrec|abbreviation|record|ML)\b')
PROOF = re.compile(r'^(proof\b|  (by|apply|using|unfolding)\b)')


def plant(path, name):
    lines = open(path).read().split('\n')
    i = next(k for k, l in enumerate(lines) if re.match(r'^(lemma|theorem|corollary) ' + re.escape(name) + r'\b', l))
    k = next(j for j in range(i + 1, len(lines)) if TOP.match(lines[j]))
    m = re.search(r'\s(by|using|unfolding)\s', lines[i])
    if m and lines[i].count('"') >= 2 and lines[i].rfind('"') < m.start():
        stmt = [lines[i][:m.start()]]
    else:
        j = next(j for j in range(i + 1, k) if PROOF.match(lines[j]))
        stmt = lines[i:j]
    lines[i:k] = ['declare [[quick_and_dirty]]'] + stmt + ['  sorry', 'declare [[quick_and_dirty = false]]', '']
    open(path, 'w').write('\n'.join(lines))


def build(tree, session):
    args = [ISABELLE, 'build', '-o', 'timeout=1800']
    for d in DIRS:
        args += ['-d', os.path.join(tree if d in COPY else os.path.join(ROOT, 'spec/isabelle'), d)]
    args.append(session)
    r = subprocess.run(args, capture_output=True, text=True)
    log = subprocess.run([ISABELLE, 'build_log', '-H', 'Error', session], capture_output=True, text=True).stdout
    return r.returncode, r.stdout + log


def fresh():
    t = tempfile.mkdtemp(prefix='gate_negtest_')
    for d in COPY:
        shutil.copytree(os.path.join(ROOT, 'spec/isabelle', d), os.path.join(t, d))
    return t


def main():
    ok = True
    t = fresh()
    rc, out = build(t, 'HQC_FINAL')
    print(f'control (nothing planted): build exit {rc}', 'OK' if rc == 0 else 'FAIL')
    ok &= rc == 0
    shutil.rmtree(t)
    for d, f, name, session, expect in CASES:
        t = fresh()
        plant(os.path.join(t, d, f), name)
        rc, out = build(t, session)
        m = re.search(r'ORACLE GATE: (\S+) depends on a proof hole', out)
        good = rc != 0 and m is not None and m.group(1) == expect
        print(f'plant {d}/{f}:{name}: build exit {rc}, gate names {m.group(1) if m else None}, expected {expect}',
              'OK' if good else 'FAIL')
        ok &= good
        shutil.rmtree(t)
    # Axiom plant: a hand-written axiom whose name looks like a generated type axiom must fail the
    # axiom gate of Final_Gate, which accepts type axioms by statement, not by name.
    t = fresh()
    f = os.path.join(t, 'hqc-final', 'Inst51_Nonvac.thy')
    src = open(f).read()
    src = src.replace('context includes cryptol_syntax begin',
                      'axiomatization foo_ext :: bool where foo_ext: "foo_ext"\n\ncontext includes cryptol_syntax begin', 1)
    open(f, 'w').write(src)
    rc, out = build(t, 'HQC_FINAL')
    m = re.search(r'AXIOM GATE: axioms that are neither definitions nor generated type axioms: (.*)', out)
    good = rc != 0 and m is not None and m.group(1).strip() == 'Inst51_Nonvac.foo_ext'
    print(f'plant axiom foo_ext: build exit {rc}, gate names {m.group(1).strip() if m else None}', 'OK' if good else 'FAIL')
    ok &= good
    shutil.rmtree(t)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
