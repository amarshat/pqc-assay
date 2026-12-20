#!/usr/bin/env python3
"""Negative test of the join gate in spec/isabelle/hqc-final/Final_Gate.thy.

Builds HQC_FINAL from fresh copies of spec/isabelle/hqc-final: the control (unchanged) must build, and
each plant must fail the build with a JOIN GATE message. The plants keep every proof valid, so only
the gate can reject them:
  false_hyp       rt51_goal_hqc1 gains the hypothesis False (proved from it).
  shadow          Goal51_Close redefines rtGoal51_1 locally as the identity on msg.
  nonvac_trivial  rt51_inst_zero_hqc1 is replaced by msg = msg.
Usage: scripts/isabelle_join_gate_negtest.py   (exit 0 iff the control builds and every plant is caught)
"""
import os, re, shutil, subprocess, sys, tempfile
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TMP = tempfile.mkdtemp(prefix='jgneg')
ISA = R + '/.tools/bin/isabelle'
DIRS = ['hqc', 'hqc-rm', 'hqc-dec', 'hqc-gf8', 'hqc-rs', 'hqc-rs51']
def build(final):
    args = [ISA, 'build', '-d', final]
    for d in DIRS: args += ['-d', R + '/spec/isabelle/' + d]
    return subprocess.run(['nice', '-n', '10'] + args + ['HQC_FINAL'], capture_output=True, text=True)
def plant(name, fname, fn):
    t = os.path.join(TMP, name)
    shutil.rmtree(t, ignore_errors=True)
    shutil.copytree(R + '/spec/isabelle/hqc-final', t)
    if fname:
        p = t + '/' + fname; s = open(p).read(); n = fn(s); assert n != s, name; open(p, 'w').write(n)
    r = build(t); out = r.stdout + r.stderr
    m = re.search(r'JOIN GATE: [^\n]*', out)
    print(f'{name}: rc={r.returncode} ' + (m.group(0)[:160] if m else ('(no JOIN GATE message) ' + out.strip().split('\n')[-1][:160])), flush=True)
    return r.returncode, bool(m)
res = []
res.append(('control',) + plant('control', None, None))
res.append(('false_hyp',) + plant('false_hyp', 'Goal51_Close.thy', lambda s: s.replace(
    '    and de: "degree (Pl (L e)) < 17669"\n', '    and de: "degree (Pl (L e)) < 17669" and bogus: "False"\n', 1).replace(
    '  using rt51_inst_hqc1[OF assms] by (simp add: rtGoal51_1_def)', '  using bogus by simp', 1)))
TY = '"([16][8]) \\<Rightarrow> (([277][64]) \\<Rightarrow> (([277][64]) \\<Rightarrow> (([277][64]) \\<Rightarrow> (([277][64]) \\<Rightarrow> (([277][64]) \\<Rightarrow> (([277][64]) \\<Rightarrow> ([16][8])))))))"'
res.append(('shadow',) + plant('shadow', 'Goal51_Close.thy', lambda s: s.replace(
    'theorem rt51_goal_hqc1:', 'definition rtGoal51_1 :: ' + TY + ' where "rtGoal51_1 msg x y h r1 r2 e = msg"\n\ntheorem rt51_goal_hqc1:', 1).replace(
    '  using rt51_inst_hqc1[OF assms] by (simp add: rtGoal51_1_def)', '  by (simp add: rtGoal51_1_def)', 1)))
res.append(('nonvac_trivial',) + plant('nonvac_trivial', 'Inst51_Nonvac.thy', lambda s: re.sub(
    r'theorem rt51_inst_zero_hqc1:\n.*?\n  by \(simp_all add: L_zero Pl_replicate0 bw_zero\)',
    'theorem rt51_inst_zero_hqc1: "(msg :: (16, (8, bool) seq) seq) = msg"\n  by simp', s, count=1, flags=re.S)))
ok = res[0][1] == 0 and all(rc != 0 and m for _, rc, m in res[1:])
print('JOIN GATE NEGTEST', 'OK' if ok else 'FAILED'); sys.exit(0 if ok else 1)
