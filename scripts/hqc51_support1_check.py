#!/usr/bin/env python3
"""Check, on the bitcode, the assumed spec of vect_generate_random_support1 (the x, y rejection loop).

samp51_<p>.saw assumes gen_support1_spec: called with the support array zeroed, the function leaves
every entry below n. The loop has no iteration bound, so SAW does not run it. The spec follows from
two facts without any reasoning about the loop:

  (a) every store the function makes into memory reachable from its support argument stores the
      return value of barrett_reduce, the function never passes that pointer (or one derived from it)
      to a call and never stores it, and the only memory its callees may write is the XOF context and
      the local rand_bytes buffer (xof_get_bytes, whose assumed spec writes only those) ; and
  (b) barrett_reduce returns a value below n for every 32-bit input (proved in samp51_<p>.saw on the
      same bitcode).

Then "every support entry is below n" holds on entry (the array is zero: SAW checks this at the call
in vect_sample_fixed_weight1, the spec's precondition) and after every store, so it holds whenever the
function returns, however many iterations ran.

This script checks (a) on build/hqc51/decrypt51_<p>.bc: it extracts the function, removes the -O0
optnone attribute from the extracted copy so that LLVM's mem2reg pass can promote the locals (the
analysis trusts mem2reg, as the proof trusts the compiler), and checks every instruction that touches
memory. It also checks that samp51_<p>.saw proves the barrett_reduce bound, and that the bitcode on
disk is the one the samp51 log records.
"""
import hashlib
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
LLVM = os.environ.get('LLVM_BIN', '/opt/homebrew/opt/llvm@22/bin')
FN = 'vect_generate_random_support1'
N = {1: 17669, 3: 35851, 5: 57637}
CALLS = {'xof_get_bytes', 'is_less', 'barrett_reduce', 'is_equal', 'llvm.memset.p0.i64'}


def ir_after_mem2reg(bc, tmp, mutate=None):
    ex = os.path.join(tmp, 'f.bc')
    subprocess.run([f'{LLVM}/llvm-extract', f'-func={FN}', bc, '-o', ex], check=True)
    ll = subprocess.run([f'{LLVM}/llvm-dis', ex, '-o', '-'], check=True, capture_output=True, text=True).stdout
    if mutate:
        ll = mutate(ll)
    src = os.path.join(tmp, 'f.ll')
    open(src, 'w').write(ll.replace(' optnone ', ' '))
    out = subprocess.run([f'{LLVM}/opt', '-passes=mem2reg', '-S', src, '-o', '-'], check=True,
                         capture_output=True, text=True).stdout
    m = re.search(r'^define [^\n]*@%s\(([^)]*)\)[^\n]*\{\n(.*?)\n\}' % FN, out, re.M | re.S)
    return m.group(1), [re.sub(r', !(dbg|llvm\.loop) !\d+', '', l).strip() for l in m.group(2).split('\n')]


def check(p, tmp, mutate=None):
    errs = []
    bc = os.path.join(ROOT, f'build/hqc51/decrypt51_{p}.bc')
    params, body = ir_after_mem2reg(bc, tmp, mutate)
    if [a.split()[-1] for a in params.split(',')] != ['%0', '%1', '%2'] or 'i16' not in params.split(',')[2]:
        errs.append(f'unexpected signature ({params})')
        return errs
    insts = [l for l in body if l and not l.startswith('#dbg') and not re.match(r'^\d+:', l)]
    if any(re.search(r'\balloca\b', l) and '[3 x i8]' not in l for l in insts):
        errs.append('mem2reg left a local other than rand_bytes')
    local = {re.match(r'(%\S+) = alloca \[3 x i8\]', l).group(1) for l in insts if re.match(r'%\S+ = alloca \[3 x i8\]', l)}
    sup = {'%1'}
    for l in insts:          # pointers derived from the support argument and the local buffer (GEP chains; SSA order)
        m = re.match(r'(%\S+) = getelementptr (?:inbounds )?(?:nuw )?[^,]+, ptr (%\S+),', l)
        if m and m.group(2) in sup:
            sup.add(m.group(1))
        if m and m.group(2) in local:
            local.add(m.group(1))
    # Whitelist: a support-derived value may only be the base of a GEP, the address of a load, or the
    # address of a store. Any other use (ptrtoint, bitcast, phi, select, icmp, call argument, return,
    # stored value) is an escape.
    for l in insts:
        used = [v for v in re.findall(r'%[\w.]+', l.split('=', 1)[1] if re.match(r'%\S+ = ', l) else l) if v in sup]
        if not used:
            continue
        if re.match(r'%\S+ = getelementptr (?:inbounds )?(?:nuw )?[^,]+, ptr %[\w.]+,', l) and \
           not any(v in sup for v in re.findall(r'%[\w.]+', l.split(', ptr ', 1)[1].split(',', 1)[1])):
            continue
        if re.match(r'%\S+ = load \S+, ptr %[\w.]+(, align \d+)?$', l):
            continue
        m = re.match(r'store \S+ (\S+), ptr (%[\w.]+)', l)
        if m and m.group(1).rstrip(',') not in sup:
            continue
        errs.append(f'support pointer escapes: {l}')
    barrett = {re.match(r'(%\S+) = call i32 @barrett_reduce\(', l).group(1) for l in insts if re.match(r'%\S+ = call i32 @barrett_reduce\(', l)}
    nstore = 0
    for l in insts:
        if l.startswith('store '):
            m = re.match(r'store (\S+) (\S+), ptr (%[\w.]+)', l)
            val, ptr = m.group(2).rstrip(','), m.group(3)
            if val in sup:
                errs.append(f'support pointer stored to memory: {l}')
            if ptr in sup:
                nstore += 1
                if m.group(1) != 'i32' or val not in barrett:
                    errs.append(f'store into support of something other than a barrett_reduce result: {l}')
            elif ptr not in local:
                errs.append(f'store to memory not local and not support: {l}')
        m = re.search(r'call \S+ @([\w.]+)\((.*)\)', l)
        if m:
            if m.group(1) not in CALLS:
                errs.append(f'unexpected call {m.group(1)}')
            args = re.findall(r'%[\w.]+', m.group(2))
            if any(a in sup for a in args):
                errs.append(f'support pointer passed to a call: {l}')
            if m.group(1) == 'xof_get_bytes' and not (args[:1] == ['%0'] and len(args) == 2 and args[1] in local):
                errs.append(f'xof_get_bytes not called on (ctx, local buffer): {l}')
            if m.group(1).startswith('llvm.memset') and not (args and (args[0] in local or any(args[0] == g for g in local))):
                pass
        if re.match(r'(%\S+ = )?(atomicrmw|cmpxchg|va_arg)\b', l):
            errs.append(f'unexpected memory instruction: {l}')
    for l in insts:   # memset: only on the local buffer
        if '@llvm.memset' in l and not any(f'ptr align 1 {g},' in l for g in local):
            errs.append(f'memset not on rand_bytes: {l}')
        if re.search(r'@llvm\.mem(cpy|move)', l):
            errs.append(f'memcpy/memmove in the function: {l}')
    if nstore != 1:
        errs.append(f'{nstore} stores into support (expected the one support[i] = candidate)')

    saw = open(os.path.join(ROOT, f'proof/hqc51/samp51_{p}.saw')).read()
    if not re.search(r'^llvm_verify m "barrett_reduce" \[\] false \(barrett_spec %d\) bitwuzla;' % N[p], saw, re.M) or \
       not re.search(r'let barrett_spec bound = do \{\n\s*x <- llvm_fresh_var "x" \(llvm_int 32\);\n\s*llvm_execute_func \[llvm_term x\];\n'
                     r'\s*r <- llvm_fresh_var "r" \(llvm_int 32\);\n\s*llvm_return \(llvm_term r\);\n\s*llvm_postcond \{\{ r < `bound \}\};\n\};', saw):
        errs.append(f'samp51_{p}.saw: barrett_reduce bound r < {N[p]} not found')
    log = open(os.path.join(ROOT, f'proof/hqc51/logs/samp51_{p}.log')).read()
    want = hashlib.sha256(open(bc, 'rb').read()).hexdigest()
    if f'sha256 {want}' not in log.split('\n', 3)[1] or not re.search(r'^saw exit 0$', log, re.M):
        errs.append(f'logs/samp51_{p}.log: not of the bitcode on disk, or no saw exit 0')
    return errs


def sub1(pat, rep):
    def f(ll):
        out, n = re.subn(pat, rep, ll, count=1)
        assert n == 1, pat
        return out
    return f


# Negative controls (--selftest): each mutates the extracted IR and must fail the check.
MUTANTS = [
    ('store the raw candidate, not the barrett_reduce result',
     sub1(r'call i32 @barrett_reduce\(i32 noundef (%\d+)\)', r'add i32 \1, 0')),
    ('memset the support array (pointer passed to a call)',
     sub1(r'(call void @llvm\.memset\.p0\.i64\(ptr align 1 )%\d+', r'\1%1')),
    ('launder the support pointer through ptrtoint/inttoptr into the xof output buffer',
     sub1(r'(call void @xof_get_bytes\(ptr noundef %\d+, ptr noundef )(%\d+)',
          r'%lau.i = ptrtoint ptr %1 to i64\n  %lau.p = inttoptr i64 %lau.i to ptr\n  \1%lau.p')),
]


def selftest():
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, mut in MUTANTS:
            errs = check(1, tmp, mut)
            print(('OK   rejected' if errs else 'FAIL accepted') + f': {name}' + (f' ({errs[0]})' if errs else ''))
            bad += not errs
    sys.exit(1 if bad else 0)


def main():
    if sys.argv[1:] == ['--selftest']:
        selftest()
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        for p in (1, 3, 5):
            errs = check(p, tmp)
            for e in errs:
                print(f'FAIL hqc-{p}: {e}')
            if not errs:
                print(f'OK hqc-{p}: {FN} stores only barrett_reduce results into support and does not leak the pointer')
            bad += bool(errs)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
