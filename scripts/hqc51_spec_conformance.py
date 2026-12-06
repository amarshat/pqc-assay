#!/usr/bin/env python3
"""Constants of the vendored HQC v5.1.0 C (target/hqc-5.1/) against the HQC specification of 2026-10-12
(https://pqc-hqc.org/doc/hqc_specifications_2026_10_12.pdf), the document that matches v5.1.0's
parameters and field. The SPEC values below are transcribed from that PDF (section noted per item).
Each item is also checked against mathematics where possible: the generator polynomial is recomputed
as prod_{i=1..2t} (X - alpha^i) over F_2[z]/(p), alpha's order is computed, and n is checked to be a
primitive prime (2 generates (Z/n)^*, so (X^n - 1)/(X - 1) is irreducible over F_2).

Not covered here (checked by reading, see docs/ASSUMPTIONS.md A-HQC51-CODE): bit and byte order, the
Reed-Muller tie rule, serialization formats. Not a substitute for the known-answer tests.

Usage: scripts/hqc51_spec_conformance.py      (exit 0 iff every check passes)
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
T = os.path.join(ROOT, 'target/hqc-5.1')

# Spec 2026-10-12. Field: Section 2 notation, "p(X) = X^8 + X^4 + X^3 + X + 1", alpha = 0x03 (notation table).
SPEC_POLY, SPEC_ALPHA = 0x11B, 0x03
# Section 5 parameter table (n1, n2 bytes, n, security bits, omega, omega_r = omega_e) and Table 6 (sRS [n1, k, d], t),
# Table 7 (rm_multiplicity).
SPEC = {
    1: dict(n1=46, n2_bytes=48, n=17669, sec=128, omega=67, omega_r=76, k=16, d=31, t=15, mult=3),
    3: dict(n1=56, n2_bytes=80, n=35851, sec=192, omega=101, omega_r=114, k=24, d=33, t=16, mult=5),
    5: dict(n1=90, n2_bytes=80, n=57637, sec=256, omega=132, omega_r=150, k=32, d=59, t=29, mult=5),
}
# Section 3.5.2, generator polynomials g1, g3, g5, low degree first.
SPEC_G = {
    1: [74, 81, 224, 114, 221, 115, 110, 88, 91, 151, 139, 151, 84, 184, 21, 242, 97, 199, 87, 113, 104, 184,
        197, 111, 89, 81, 156, 71, 128, 217, 1],
    3: [56, 180, 145, 30, 131, 105, 28, 60, 107, 33, 206, 184, 155, 249, 153, 231, 112, 11, 231, 1, 144, 201, 71,
        62, 8, 150, 142, 246, 33, 214, 26, 150, 1],
    5: [35, 203, 35, 52, 165, 121, 125, 73, 136, 42, 235, 82, 232, 122, 67, 98, 51, 188, 230, 82, 164, 117, 103,
        184, 209, 218, 244, 181, 122, 10, 25, 138, 216, 182, 225, 145, 100, 244, 5, 142, 213, 238, 15, 150, 59, 28,
        244, 222, 252, 85, 125, 59, 52, 215, 180, 34, 173, 208, 1],
}

fails = []


def check(cond, msg):
    print(('OK   ' if cond else 'FAIL ') + msg)
    if not cond:
        fails.append(msg)


def gmul(a, b, poly):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x100:
            a ^= poly
    return r


def gen_poly(t, alpha, poly):
    g = [1]
    a = 1
    for _ in range(2 * t):
        a = gmul(a, alpha, poly)
        # g := g * (X + a)   (characteristic 2: X - a = X + a)
        ng = [0] * (len(g) + 1)
        for i, c in enumerate(g):
            ng[i + 1] ^= c
            ng[i] ^= gmul(c, a, poly)
        g = ng
    return g


def order(alpha, poly):
    x, k = alpha, 1
    while x != 1:
        x = gmul(x, alpha, poly)
        k += 1
    return k


def primitive_prime(n):
    if n < 3 or any(n % d == 0 for d in range(2, int(n ** 0.5) + 1)):
        return False
    m = n - 1
    qs = {q for q in range(2, int(m ** 0.5) + 2) if m % q == 0 and all(q % d for d in range(2, int(q ** 0.5) + 1))}
    r = m
    for q in range(2, int(m ** 0.5) + 2):
        while r % q == 0:
            r //= q
    if r > 1:
        qs.add(r)
    return all(pow(2, m // q, n) != 1 for q in qs)


def cparams(p):
    txt = open(os.path.join(T, f'hqc-{p}', 'parameters.h')).read()
    d = {k: int(v, 0) for k, v in re.findall(r'#define (PARAM_\w+)\s+(0x[0-9A-Fa-f]+|\d+)\b', txt)}
    m = re.search(r'#define RS_POLY_COEFS \\\s*(.*?)///', txt, re.S)
    d['RS_POLY_COEFS'] = [int(x) for x in re.findall(r'\d+', m.group(1))]
    return d


def main():
    gfh = open(os.path.join(T, 'code/gf.h')).read()
    calpha = int(re.search(r'gf_alpha\s*=\s*(0x[0-9A-Fa-f]+|\d+)', gfh).group(1), 0)
    check(calpha == SPEC_ALPHA, f'gf_alpha = {calpha:#x} (spec {SPEC_ALPHA:#x})')
    check(order(SPEC_ALPHA, SPEC_POLY) == 255, f'alpha = 3 has order 255 in F_2[z]/({SPEC_POLY:#x})')
    for p in (1, 3, 5):
        s, c = SPEC[p], cparams(p)
        check(c['PARAM_GF_POLY'] == SPEC_POLY, f'hqc-{p} PARAM_GF_POLY = {c["PARAM_GF_POLY"]:#x}')
        for ck, sv in [('PARAM_N', s['n']), ('PARAM_N1', s['n1']), ('PARAM_N2', 8 * s['n2_bytes']),
                       ('PARAM_OMEGA', s['omega']), ('PARAM_OMEGA_R', s['omega_r']),
                       ('PARAM_OMEGA_E', s['omega_r']), ('PARAM_SECURITY', s['sec']), ('PARAM_K', s['k']),
                       ('PARAM_G', s['d']), ('PARAM_T', s['t'])]:
            check(c.get(ck) == sv, f'hqc-{p} {ck} = {c.get(ck)} (spec {sv})')
        check(c['PARAM_N1N2'] == s['n1'] * 8 * s['n2_bytes'], f'hqc-{p} PARAM_N1N2 = n1 * n2')
        check(8 * s['n2_bytes'] == 128 * s['mult'], f'hqc-{p} n2 = 128 * rm_multiplicity ({s["mult"]})')
        check(s['k'] * 8 == s['sec'], f'hqc-{p} k = security / 8 bytes')
        check(s['d'] == 2 * s['t'] + 1, f'hqc-{p} d = 2t + 1')
        check(primitive_prime(s['n']), f'hqc-{p} n = {s["n"]} is a primitive prime')
        check(s['n'] > c['PARAM_N1N2'], f'hqc-{p} n > n1 n2')
        g = gen_poly(s['t'], SPEC_ALPHA, SPEC_POLY)
        check(SPEC_G[p] == g, f'hqc-{p} spec generator polynomial = prod_(i=1..{2 * s["t"]}) (X - alpha^i)')
        check(c['RS_POLY_COEFS'] == g, f'hqc-{p} RS_POLY_COEFS = prod_(i=1..{2 * s["t"]}) (X - alpha^i)')
    print(f'{len(fails)} failure(s)')
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
