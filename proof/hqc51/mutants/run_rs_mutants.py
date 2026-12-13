#!/usr/bin/env python3
"""Seeded-bug campaign on the HQC v5.1.0 Reed-Solomon decoder (target/hqc-5.1/code/reed_solomon.c), hqc-1.

Each mutant is one hand-written source change of the kind a constant-time rewrite can introduce (an
off-by-one bound, a dropped state update, a wrong mask). For each, in a temporary copy of the tree
(the vendored file in the repository is never changed):
  1. apply the change to the copy of reed_solomon.c and regenerate the split form (gen_hqc51.py);
  2. compile and run rsdec51_1.saw with its `fails` lines removed: every step of the decoder against
     RSDec51.cry, then reed_solomon_decode_split against rsDecode;
  3. compile and run bmeq51_1.saw with its `fails` lines removed: the vendored
     compute_error_locator_polynomial against the split form, C against C.
SAW stops at the first llvm_verify that does not hold. The run records that call (from the stack trace
SAW prints), whether SAW printed a counterexample, and the wall time. The unmutated tree is run first as
a control and must pass both scripts.

Usage: python3 proof/hqc51/mutants/run_rs_mutants.py [mutant-id ...] > proof/hqc51/mutants/results.log
Needs the SAW toolchain of scripts/setup.sh, clang, and for bmeq the x86_64 cross compiler (DEC_CC).
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
CLANG = os.environ.get('CLANG', 'clang')
AVX_CLANG = os.environ.get('AVX_CLANG', '/opt/homebrew/opt/llvm@22/bin/clang')

# (id, function, description, old text, new text). Each old text must occur exactly once.
MUTANTS = [
    ('syn-skip', 'compute_syndromes', 'inner loop starts at position 2, skipping codeword byte 1',
     'for (size_t j = 1; j < PARAM_N1; ++j) {', 'for (size_t j = 2; j < PARAM_N1; ++j) {'),
    ('syn-c0', 'compute_syndromes', 'constant term cdw[0] not added',
     '        syndromes[i] ^= cdw[0];\n', '\n'),
    ('bm-bound', 'compute_error_locator_polynomial', 'one iteration fewer (2t-1)',
     'for (mu = 0; mu < (2 * PARAM_T); ++mu) {', 'for (mu = 0; mu < (2 * PARAM_T - 1); ++mu) {'),
    ('bm-drho', 'compute_error_locator_polynomial', 'd_rho not updated on a length change',
     '        d_rho ^= promote_mask & (d_mu ^ d_rho);\n', '\n'),
    ('bm-len-mask', 'compute_error_locator_polynomial', 'length updated whenever the discrepancy is nonzero',
     'deg_sigma ^= promote_mask & (deg_x_sigma_rho ^ deg_sigma);',
     'deg_sigma ^= d_nonzero_mask & (deg_x_sigma_rho ^ deg_sigma);'),
    ('bm-grow-cmp', 'compute_error_locator_polynomial', 'length-growth comparison with operands swapped',
     '(uint16_t)(deg_sigma_mu - deg_x_sigma_rho) >> 15', '(uint16_t)(deg_x_sigma_rho - deg_sigma_mu) >> 15'),
    ('bm-upd-bound', 'compute_error_locator_polynomial', 'sigma update stops one coefficient early (i <= mu)',
     'for (i = 1; (i <= mu + 1) && (i <= PARAM_T); ++i) {\n            sigma[i] ^=',
     'for (i = 1; (i <= mu) && (i <= PARAM_T); ++i) {\n            sigma[i] ^='),
    ('bm-disc-idx', 'compute_error_locator_polynomial', 'next discrepancy reads syndrome[mu - i]',
     'd_mu ^= gf_mul(sigma[i], syndrome[mu + 1 - i]);', 'd_mu ^= gf_mul(sigma[i], syndrome[mu - i]);'),
    ('ev-top', 'evaluate_poly_at_powers', 'top coefficient sigma_t not evaluated',
     'for (uint16_t j = 1; j <= PARAM_T; ++j) {', 'for (uint16_t j = 1; j < PARAM_T; ++j) {'),
    ('bi-unsafe', 'batch_inverse', 'zero entries not replaced by 1 in the prefix product',
     'acc = gf_mul(acc, safe_a);', 'acc = gf_mul(acc, a[i]);'),
    ('ce-even', 'correct_errors', 'Forney denominator from the even part of sigma',
     'for (uint16_t i = 1; i <= PARAM_T; i += 2) {', 'for (uint16_t i = 0; i <= PARAM_T; i += 2) {'),
    ('ce-z-sigma', 'correct_errors', 'evaluator misses the sigma_(i+1) term',
     '        z[i + 1] ^= sigma[i + 1];\n', '\n'),
    ('ce-valid', 'correct_errors', 'correction not masked by a nonzero denominator',
     'uint16_t valid = has_error & den_nonzero;', 'uint16_t valid = has_error;'),
]

COPY = ['target/hqc-5.1', 'proof/hqc51', 'proof/hqc', 'model/cryptol', 'scripts']


def sh(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, shell=True, capture_output=True, text=True)


def strip_fails(src, dst):
    lines = [l for l in open(src).read().split('\n') if not l.lstrip().startswith('fails ')]
    open(dst, 'w').write('\n'.join(lines))
    return lines


def run_saw(tree, script):
    d = os.path.join(tree, 'proof/hqc51')
    stripped = os.path.join(d, '_m_' + script)
    lines = strip_fails(os.path.join(d, script), stripped)
    env = dict(os.environ, CRYPTOLPATH=f'{tree}/model/cryptol/hqc51:{tree}/model/cryptol/hqc')
    t0 = time.time()
    r = subprocess.run([os.path.join(ROOT, '.tools/bin/saw'), os.path.basename(stripped)], cwd=d, env=env,
                       capture_output=True, text=True)
    dt = time.time() - t0
    out = r.stdout + r.stderr
    if os.environ.get('RSMUT_OUT'):
        open(os.path.join(os.environ['RSMUT_OUT'], script + '.out'), 'w').write(out)
    if r.returncode == 0:
        return 'holds', None, dt, out
    # The stack trace of the failing call ends with its script line, marked "(at top level)".
    m = re.search(r'_m_' + re.escape(script) + r':(\d+):[\d:-]+ \(at top level\)', out)
    where = None
    if m:
        ln = int(m.group(1))
        call = re.search(r'llvm_verify m "(\w+)"', lines[ln - 1])
        where = call.group(1) if call else f'line {ln}'
    if 'Counterexample' in out:
        kind = 'counterexample'
    elif 'Error during memory load' in out or 'Error during memory store' in out:
        kind = 'memory error'
    else:
        kind = 'error'
    return kind, where, dt, out


def build(tree):
    inc = '-I target/hqc-5.1/hqc-1 -I target/hqc-5.1/code -I target/hqc-5.1/kem'
    os.makedirs(os.path.join(tree, 'build/hqc51'), exist_ok=True)
    steps = [
        'python3 proof/hqc51/gen_hqc51.py',
        f'{CLANG} -c -emit-llvm -O0 -g {inc} -o build/hqc51/rsdec51_1.bc proof/hqc51/rs_split51.c',
        f'{AVX_CLANG} --target=x86_64-apple-darwin -isysroot $(xcrun --show-sdk-path) -D_FORTIFY_SOURCE=0 '
        f'-O0 -g -c -emit-llvm -I proof/hqc51 {inc} -o build/hqc51/bmeq51_1.bc proof/hqc51/bmeq51.c',
    ]
    for s in steps:
        r = sh(s, tree)
        if r.returncode != 0:
            return f'build step failed: {s}\n{r.stdout}{r.stderr}'
    return None


def trial(mid, old, new):
    tree = tempfile.mkdtemp(prefix='rsmut_')
    try:
        for c in COPY:
            shutil.copytree(os.path.join(ROOT, c), os.path.join(tree, c), symlinks=True)
        if old is not None:
            f = os.path.join(tree, 'target/hqc-5.1/code/reed_solomon.c')
            src = open(f).read()
            assert src.count(old) == 1, (mid, src.count(old))
            open(f, 'w').write(src.replace(old, new))
        err = build(tree)
        if err:
            return {'build': err}
        res = {}
        for script in ('rsdec51_1.saw', 'bmeq51_1.saw'):
            kind, where, dt, out = run_saw(tree, script)
            res[script] = (kind, where, dt)
            if kind not in ('holds', 'counterexample'):
                res[script + ':tail'] = '\n'.join(out.strip().split('\n')[-12:])
        return res
    finally:
        shutil.rmtree(tree, ignore_errors=True)


def show(mid, res):
    if 'build' in res:
        print(f'{mid}: BUILD FAILED\n{res["build"]}')
        return
    parts = []
    for script in ('rsdec51_1.saw', 'bmeq51_1.saw'):
        kind, where, dt = res[script]
        parts.append(f'{script.split("_")[0]}: {kind}' + (f' at {where}' if where else '') + f' ({dt:.0f} s)')
    print(f'{mid}: ' + '; '.join(parts), flush=True)
    for script in ('rsdec51_1.saw', 'bmeq51_1.saw'):
        if script + ':tail' in res:
            print('  ' + res[script + ':tail'].replace('\n', '\n  '), flush=True)


def main():
    want = set(sys.argv[1:])
    print(f'DATE {time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}', flush=True)
    res = trial('control', None, None)
    show('control', res)
    ok = 'build' not in res and all(res[s][0] == 'holds' for s in ('rsdec51_1.saw', 'bmeq51_1.saw'))
    if not ok:
        print('CONTROL FAILED: the unmutated tree must pass both scripts')
        return 1
    for mid, fn, desc, old, new in MUTANTS:
        if want and mid not in want:
            continue
        print(f'# {mid} [{fn}] {desc}', flush=True)
        show(mid, trial(mid, old, new))
    return 0


if __name__ == '__main__':
    sys.exit(main())
