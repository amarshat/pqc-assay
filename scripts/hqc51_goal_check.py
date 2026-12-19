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

  5. Against edits that keep the text above but change the meaning: rt51_goal_hqc<p> has exactly
     the hypotheses of Inst51_Close.rt51_inst_hqc<p> (whose non-vacuity Inst51_Nonvac shows); no
     theory other than the lifted Goal51.thy defines or declares rtGoal51_<p>; rt_spec has no
     precondition (llvm_precond, llvm_assert, llvm_equal); rt_tac is the expected tactic; no hqc51
     SAW script uses admit, assume_unsat or an unsafe solver option, or rebinds a Cryptol definition
     name with `let`; every `check "N" @{thm M}` line of Final_Gate has N = M.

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

    # 5. meaning-preserving edits the shape checks above would miss
    def assumes(path, name):
        t = read(path)
        mm = re.search(r'theorem %s:\n(.*?)  shows ' % name, t, re.S)
        return ' '.join(mm.group(1).split()) if mm else None
    ag = assumes('spec/isabelle/hqc-final/Goal51_Close.thy', f'rt51_goal_hqc{p}')
    ai = assumes('spec/isabelle/hqc-final/Inst51_Close.thy', f'rt51_inst_hqc{p}')
    if ag is None or ai is None or ag != ai:
        errs.append(f'rt51_goal_hqc{p} does not have exactly the fixes and hypotheses of rt51_inst_hqc{p}')
    for dp, _, fs in os.walk(os.path.join(ROOT, 'spec/isabelle')):
        for f in fs:
            if not f.endswith('.thy') or (f == 'Goal51.thy' and dp.endswith('hqc-final')):
                continue
            t = open(os.path.join(dp, f)).read()
            if re.search(r'\b(definition|abbreviation|fun|primrec|consts|axiomatization|notation|local_setup|setup)\b[^\n]*\brtGoal51_%d\b' % p, t):
                errs.append(f'{os.path.relpath(os.path.join(dp, f), ROOT)} defines or declares rtGoal51_{p}')
    if not re.search(r'using rt51_inst_hqc%d\[OF assms\] by \(simp add: rtGoal51_%d_def\)' % (p, p), read('spec/isabelle/hqc-final/Goal51_Close.thy')):
        errs.append(f'Goal51_Close.thy: rt51_goal_hqc{p} is not proved from rt51_inst_hqc{p} and rtGoal51_{p}_def')
    if re.search(r'llvm_(precond|assert|equal)\b', body):
        errs.append(f'{rel}: rt_spec has a precondition')
    if [t.strip() for t in re.findall(r'^let rt_tac = (.*)$', saw, re.M)] != ['do { goal_eval_unint rt_steps; w4_unint_z3 rt_steps; };']:
        errs.append(f'{rel}: rt_tac is not the expected tactic')
    return errs


UNSAFE = re.compile(r'\b(admit|assume_unsat|assume_valid|quickcheck|trivial|enable_lax_\w+|disable_\w+|crucible_unsafe\w*)\b')


def global_checks():
    errs = []
    cry_names = set()
    for d in ('model/cryptol/hqc51', 'model/cryptol/hqc'):
        for f in os.listdir(os.path.join(ROOT, d)):
            if f.endswith('.cry'):
                cry_names |= set(re.findall(r'^([a-z][A-Za-z0-9_\']*)\s*(?::|[^=\n]*=)', read(f'{d}/{f}'), re.M))
    sawdir = os.path.join(ROOT, 'proof/hqc51')
    for f in sorted(os.listdir(sawdir)):
        if not f.endswith('.saw'):
            continue
        code = re.sub(r'//[^\n]*', '', open(os.path.join(sawdir, f)).read())
        for u in sorted(set(UNSAFE.findall(code))):
            errs.append(f'proof/hqc51/{f}: uses {u}')
        for name in re.findall(r'^\s*let\s+([A-Za-z_][A-Za-z0-9_\']*)', code, re.M):
            if name in cry_names:
                errs.append(f'proof/hqc51/{f}: let {name} shadows a Cryptol definition')
    gate = read('spec/isabelle/hqc-final/Final_Gate.thy')
    for n, m in re.findall(r'check "([^"]+)" @\{thm ([^}]+)\}', gate):
        if n != m.strip():
            errs.append(f'Final_Gate.thy: check "{n}" names @{{thm {m}}}')
    return errs


def main():
    bad = 0
    g = global_checks()
    for e in g:
        print(f'FAIL: {e}')
    bad += bool(g)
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
