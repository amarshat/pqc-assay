#!/usr/bin/env python3
"""Check the Berlekamp-Massey join in decrypt51_<p>.saw.

decrypt51_<p>.saw proves, on one bitcode file and in one run,

  (A) obm:  compute_error_locator_polynomial_split meets bm_spec
            (sigma_out == bm syn sig0, for fresh sig0 and read-only syn), and
  (B) bm_equiv51 meets eq_spec: the glue runs the vendored compute_error_locator_polynomial into s1
      and the split form into s2, both starting from the same sig0 and reading the same read-only
      syn, and the two buffers end equal.

From (A) and (B), the vendored function writes bm syn sig0 for every sig0 and syn, which is bm_spec
for the vendored function. SAW has no rule for that step, so the script enters it with
llvm_unsafe_assume_spec. A direct proof of the vendored function against bm (field operations
uninterpreted) did not finish in 45 minutes with z3 (proof/hqc51/experiments/bmdirect_1.saw).

This script checks, per parameter set, that the step is the one described:

  1. bm_spec is bound once, and the same binding is used for (A) and for the assumed spec, both with
     mut = false; (A) is an llvm_verify of compute_error_locator_polynomial_split and the assumption
     names compute_error_locator_polynomial.
  2. eq_spec (B) has bm_spec's preconditions: sigma a fresh writable (t+1)-entry array whose value sig0
     is also written to s2 before the call, syn a fresh read-only 30/32/58-entry array, zeroize before
     and after, and the postcondition a == b on the two sigma buffers only. (B) is verified with
     mut = false.
  3. The glue bm_equiv51 in decrypt_split51.c is exactly the two calls, vendored(s1, syndromes) then
     split(s2, syndromes), and neither function is defined in the glue.
  4. Both (A) and (B) precede the assumption in the script, and the committed log is of this script
     (SHA-256) and records saw exit 0.
"""
import hashlib
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
NSYN = {1: 30, 3: 32, 5: 58}
NSIG = {1: 16, 3: 17, 5: 30}  # t + 1


def read(rel):
    return open(os.path.join(ROOT, rel)).read()


def body_of(saw, name):
    m = re.search(r'^let %s mut = do \{\n(.*?)\n\};' % name, saw, re.M | re.S)
    return [l.strip() for l in m.group(1).split('\n')] if m else None


def check(p):
    errs = []
    rel = f'proof/hqc51/decrypt51_{p}.saw'
    saw = read(rel)
    ns = NSYN[p]
    nsg = NSIG[p]

    if len(re.findall(r'^let bm_spec mut', saw, re.M)) != 1:
        errs.append('bm_spec is not bound exactly once')
    bm = body_of(saw, 'bm_spec')
    want_pre = [f'(sp, sig0) <- fresh16 "sigma" {nsg} false;', f'(yp, syn) <- fresh16 "syn" {ns} true;',
                'zeroize;', 'llvm_execute_func [sp, yp];', 'zeroize_post;']
    if not bm or bm[:5] != want_pre or len(bm) != 6 or not bm[5].startswith('llvm_points_to sp (llvm_term (if mut then'):
        errs.append(f'bm_spec body is not the expected shape: {bm}')
    else:
        t = int(re.search(r'bm`\{(\d+)\} syn sig0', bm[5]).group(1))
        if not bm[5].endswith('else {{ bm`{%d} syn sig0 }}));' % t):
            errs.append('bm_spec postcondition (mut = false) is not bm syn sig0')

    a = re.search(r'^obm <- llvm_verify m "compute_error_locator_polynomial_split" its false \(bm_spec false\) bm_tac;', saw, re.M)
    u = re.search(r'^obm0 <- llvm_unsafe_assume_spec m "compute_error_locator_polynomial" \(bm_spec false\);', saw, re.M)
    if not a:
        errs.append('(A) llvm_verify of the split form against bm_spec false not found')
    if not u:
        errs.append('assumed spec for the vendored function is not bm_spec false')

    eqs = [m.start() for m in re.finditer(r'^let eq_spec mut = do \{', saw, re.M)]
    if not eqs:
        errs.append('eq_spec not found')
    else:
        last = saw[eqs[-1]:]
        eq = [l.strip() for l in re.match(r'let eq_spec mut = do \{\n(.*?)\n\};', last, re.S).group(1).split('\n')]
        want = [f'(s1p, sig0) <- fresh16 "sigma" {nsg} false;', f's2p <- llvm_alloc (llvm_array {nsg} (llvm_int 16));',
                'llvm_points_to s2p (llvm_term sig0);', f'(yp, syn) <- fresh16 "syn" {ns} true;', 'zeroize;',
                'llvm_execute_func [s1p, s2p, yp];', 'zeroize_post;',
                f'a <- llvm_fresh_var "a" (llvm_array {nsg} (llvm_int 16));',
                f'b <- llvm_fresh_var "b" (llvm_array {nsg} (llvm_int 16));',
                'llvm_points_to s1p (llvm_term a);', 'llvm_points_to s2p (llvm_term b);',
                'llvm_postcond {{ a == b ^ (if mut then [1] # zero else zero) }};']
        if eq != want:
            errs.append(f'eq_spec (the one in force at bm_equiv51) differs from the expected shape: {eq}')
    b = re.search(r'^llvm_verify m "bm_equiv51" \[gm, gi\] false \(eq_spec false\) eq_tac;', saw, re.M)
    if not b:
        errs.append('(B) llvm_verify of bm_equiv51 with eq_spec false not found')
    if a and b and u and not (a.start() < u.start() and b.start() < u.start()):
        errs.append('(A) and (B) do not both precede the assumption')

    glue = read('proof/hqc51/decrypt_split51.c')
    g = re.search(r'void bm_equiv51\(uint16_t \*s1, uint16_t \*s2, const uint16_t \*syndromes\) \{\n(.*?)\n\}', glue, re.S)
    if not g or [l.strip() for l in g.group(1).split('\n') if l.strip()] != [
            'compute_error_locator_polynomial(s1, syndromes);', 'compute_error_locator_polynomial_split(s2, syndromes);']:
        errs.append('bm_equiv51 glue is not exactly the two calls')
    if re.search(r'^\S.*\bcompute_error_locator_polynomial(_split)?\s*\([^;]*\)\s*\{', glue, re.M):
        errs.append('the glue defines one of the two functions itself')

    # The source text above can be fooled by the preprocessor (a #define renaming one call): check the
    # calls bm_equiv51 makes in the bitcode SAW loaded, when it is on disk (make hqc51-decrypt builds it).
    bc = os.path.join(ROOT, f'build/hqc51/decrypt51_{p}.bc')
    llvm = os.environ.get('LLVM_BIN', '/opt/homebrew/opt/llvm@22/bin')
    if os.path.exists(bc) and os.path.exists(f'{llvm}/llvm-dis'):
        import subprocess
        ll = subprocess.run(f'"{llvm}/llvm-extract" -func=bm_equiv51 "{bc}" -o - | "{llvm}/llvm-dis" -o -',
                            shell=True, capture_output=True, text=True).stdout
        calls = re.findall(r'call \S+ @([\w.]+)\(', ll.split('define', 1)[1] if 'define' in ll else '')
        calls = [c for c in calls if not c.startswith('llvm.dbg')]
        if calls != ['compute_error_locator_polynomial', 'compute_error_locator_polynomial_split']:
            errs.append(f'bm_equiv51 in the bitcode calls {calls}')
    else:
        print(f'NOTE hqc-{p}: build/hqc51/decrypt51_{p}.bc or LLVM not found; bitcode call check skipped')
    # (A) must come from llvm_verify of every iteration, not an assumption.
    its = re.findall(r'^its <- (.*)$', saw, re.M)
    want = r'for \(eval_list \{\{ \[0 \.\. %d\] : \[%d\]\[16\] \}\}\) \(\\mt -> llvm_verify m "bm_iter" \[gm, gi\] false \(it_spec \(eval_int mt\) false\) bitwuzla\);' % (2 * (NSIG[p] - 1) - 1, 2 * (NSIG[p] - 1))
    if len(its) != 1 or not re.fullmatch(want, its[0]):
        errs.append(f'its is not bound once to llvm_verify of bm_iter for all {2 * (NSIG[p] - 1)} iterations: {its}')

    log = read(f'proof/hqc51/logs/decrypt51_{p}.log')
    m = re.search(r'^SCRIPT \S+ sha256 ([0-9a-f]{64})', log, re.M)
    if not m or m.group(1) != hashlib.sha256(open(os.path.join(ROOT, rel), 'rb').read()).hexdigest():
        errs.append(f'logs/decrypt51_{p}.log: SCRIPT sha256 missing or differs from {rel}')
    if not re.search(r'^saw exit 0$', log, re.M):
        errs.append(f'logs/decrypt51_{p}.log: does not record saw exit 0')
    return errs


def ct_spec_check():
    """The is_zero / make_nonzero_mask specs assumed on the shipped build are the ones ct_helpers.saw
    proves on the fallback build, with post instantiated to isZ / nzMask (read step 2 covers the barrier)."""
    errs = []
    ct = read('proof/hqc51/ct_helpers.saw')
    proved = {}
    for name, fn, post in (('iz_spec', 'is_zero', 'isZ'), ('nz_spec', 'make_nonzero_mask', 'nzMask')):
        m = re.search(r'^let %s post = do \{\n(.*?)\n\};' % name, ct, re.M | re.S)
        if not m or f'llvm_verify m "{fn}" [] false ({name} (\\x -> {{{{ {post} x }}}})) z3;' not in ct:
            errs.append(f'ct_helpers.saw: {fn} not proved against {post}')
            continue
        proved[name] = m.group(1).replace('(post x)', '{{ %s x }}' % post)
    if not re.search(r'^saw exit 0$', read('proof/hqc51/logs/ct_helpers.log'), re.M):
        errs.append('logs/ct_helpers.log: no saw exit 0')
    d = os.path.join(ROOT, 'proof/hqc51')
    for f in sorted(os.listdir(d)):
        if not f.endswith('.saw') or f == 'ct_helpers.saw':
            continue
        t = open(os.path.join(d, f)).read()
        for name, fn in (('iz_spec', 'is_zero'), ('nz_spec', 'make_nonzero_mask')):
            if f'llvm_unsafe_assume_spec m "{fn}" {name};' in t:
                m = re.search(r'^let %s = do \{\n(.*?)\n\};' % name, t, re.M | re.S)
                if not m or name not in proved or m.group(1) != proved[name]:
                    errs.append(f'{f}: assumed {name} differs from the one ct_helpers.saw proves')
    return errs


def main():
    bad = 0
    g = ct_spec_check()
    for e in g:
        print(f'FAIL: {e}')
    if not g:
        print('OK: every assumed is_zero / make_nonzero_mask spec is the one ct_helpers.saw proves')
    bad += bool(g)
    for p in (1, 3, 5):
        errs = check(p)
        for e in errs:
            print(f'FAIL hqc-{p}: {e}')
        if not errs:
            print(f'OK hqc-{p}: the vendored bm_spec is assumed from (split meets bm_spec) and (vendored == split) in one run')
        bad += bool(errs)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
