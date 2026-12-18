#!/usr/bin/env python3
"""Check that the SAW round-trip result and the Isabelle round-trip theorem compose by instantiation.

roundtrip51_<p>.saw proves, for the C function roundtrip51,

    m_out == rtGoal51_<p> msg x y h r.0 r.1 r.2

where msg is the message the C reads and x, y, h, r are the SHAKE256 sampler terms. The Isabelle
theorem Goal51_Close.rt51_goal_hqc<p> proves

    rtGoal51_<p> msg x y h r1 r2 e = msg

for all seven arguments (they are `fixes`), under hypotheses on those arguments. The C-level result
is the Isabelle theorem instantiated at the SAW terms. This script checks, per parameter set:

  1. Goal51.cry defines rtGoal51_<p> with parameters msg x y h r1 r2 e, in that order.
  2. The SAW script binds `out` to exactly rtGoal51_<p> msg x y h r.0 r.1 r.2, its postcondition
     compares m_out with `out` (the unmutated run), msg is the fresh variable written to the message
     buffer passed as the fourth argument, and nothing else is in the postcondition.
  3. The Isabelle theorem fixes exactly r1 r2 e h x y msg and concludes
     rtGoal51_<p> msg x y h r1 r2 e = msg, so every argument is universally quantified.
  4. The committed SAW log is of this script (SHA-256 in its SCRIPT header line) and records
     saw exit 0 (every llvm_verify passed, every mutant rejected); the Isabelle gate (Final_Gate.thy) checks the
     theorem for proof holes and axioms.

What this does not check: that SAW's Cryptol semantics of rtGoal51_<p> and the lifted Isabelle
definition agree. That is the translator's correctness (trusted), and scripts/lift_check_all.sh
checks that spec/isabelle/hqc-final/Goal51.thy is the translator's output for Goal51.cry.
"""
import hashlib
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
ARGS = 'msg x y h r1 r2 e'


def read(rel):
    return open(os.path.join(ROOT, rel)).read()


def check(p):
    errs = []
    cry = read('model/cryptol/hqc51/Goal51.cry')
    if not re.search(r'^rtGoal51_%d %s =' % (p, re.escape(ARGS)), cry, re.M):
        errs.append(f'Goal51.cry: rtGoal51_{p} is not defined with parameters {ARGS}')

    rel = f'proof/hqc51/roundtrip51_{p}.saw'
    saw = read(rel)
    outs = re.findall(r'^\s*let out = \{\{(.*?)\}\};', saw, re.M)
    if [o.strip() for o in outs] != [f'rtGoal51_{p} msg x y h r.0 r.1 r.2']:
        errs.append(f'{rel}: out is {outs}, expected one binding to rtGoal51_{p} msg x y h r.0 r.1 r.2')
    posts = re.findall(r'llvm_postcond \{\{(.*?)\}\};', saw)
    if [q.strip() for q in posts] != ['mv == out ^ (if mut then [1] # zero else zero)']:
        errs.append(f'{rel}: postconditions {posts}')
    if 'llvm_verify m "roundtrip51" [okg, oenp, odec] false (rt_spec false) rt_tac;' not in saw:
        errs.append(f'{rel}: no unmutated llvm_verify of rt_spec')
    body = saw[saw.index('let rt_spec mut'):saw.index('let rt_steps')]
    if not re.search(r'msg <- llvm_fresh_var "msg"', body) or \
       not re.search(r'llvm_points_to_at_type mp \(llvm_array \d+ \(llvm_int 8\)\) \(llvm_term msg\);', body) or \
       'llvm_execute_func [mo, sp, tp, mp];' not in body or \
       not re.search(r'mv <- llvm_fresh_var "m_out".*\n\s*llvm_points_to_at_type mo .*\(llvm_term mv\);', body):
        errs.append(f'{rel}: msg / m_out are not the buffers passed to roundtrip51 as expected')

    log = read(f'proof/hqc51/logs/roundtrip51_{p}.log')
    if not re.search(r'^saw exit 0$', log, re.M):
        errs.append(f'logs/roundtrip51_{p}.log: does not record saw exit 0')
    m = re.search(r'^SCRIPT \S+ sha256 ([0-9a-f]{64})', log, re.M)
    if not m or m.group(1) != hashlib.sha256(open(os.path.join(ROOT, rel), 'rb').read()).hexdigest():
        errs.append(f'logs/roundtrip51_{p}.log: SCRIPT sha256 missing or differs from {rel}')

    thy = read('spec/isabelle/hqc-final/Goal51_Close.thy')
    m = re.search(r'theorem rt51_goal_hqc%d:\n  fixes (.*?) ::.*? and msg ::.*?\n(.*?)  shows "(.*?)"' % p, thy, re.S)
    if not m:
        errs.append(f'Goal51_Close.thy: rt51_goal_hqc{p} not found')
    else:
        if m.group(1).split() != ['r1', 'r2', 'e', 'h', 'x', 'y']:
            errs.append(f'Goal51_Close.thy: rt51_goal_hqc{p} fixes {m.group(1)}')
        if m.group(3) != f'rtGoal51_{p} {ARGS} = msg':
            errs.append(f'Goal51_Close.thy: rt51_goal_hqc{p} shows "{m.group(3)}"')
    if f'check "Goal51_Close.rt51_goal_hqc{p}"' not in read('spec/isabelle/hqc-final/Final_Gate.thy'):
        errs.append(f'Final_Gate.thy does not check rt51_goal_hqc{p}')
    return errs


def main():
    bad = 0
    for p in (1, 3, 5):
        errs = check(p)
        for e in errs:
            print(f'FAIL hqc-{p}: {e}')
        if not errs:
            print(f'OK hqc-{p}: roundtrip51 postcondition = rtGoal51_{p} at the SAW terms; '
                  f'rt51_goal_hqc{p} quantifies all seven arguments')
        bad += bool(errs)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
