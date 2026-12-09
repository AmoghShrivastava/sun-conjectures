#!/usr/bin/env python3
"""
Numerical check of Z.-W. Sun's Conjecture 4.23 (arXiv:2307.03086v10, eq. (4.25)):

    sum_{k>=1} [ (415k^2-343k+62)(H_{4k-1}-H_{k-1}) - (581k^2-229k-6)/(4k) ]
               / ( k(3k-1)(3k-2)(-8)^k binom(4k,k) )  =  -pi^2/4 .

This is NOT a proof, only a sanity check to 50+ digits.  Two independent
evaluations are used: (a) exact rational partial sums (fractions), (b) mpmath
floating point with library harmonic numbers / binomials.

Requires: mpmath.
"""
import sys
from fractions import Fraction as Fr
from math import comb
import mpmath as mp

mp.mp.dps = 80
ok = True
def check(name, cond, info=""):
    global ok
    ok &= bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""))

def term_exact(k, Hk1, H4k1):
    P = 415*k*k - 343*k + 62
    Q = Fr(581*k*k - 229*k - 6, 4*k)
    return (P*(H4k1 - Hk1) - Q) / (k*(3*k-1)*(3*k-2)*(-8)**k*comb(4*k, k))

# (a) exact partial sum, K terms.  |term_k| <= C k (27/2048)^k, so 60 terms give > 100 digits.
K = 60
S = Fr(0); Hk1 = Fr(0); H4k1 = Fr(11, 6)          # H_0, H_3
for k in range(1, K+1):
    tk = term_exact(k, Hk1, H4k1)
    S += tk
    Hk1 += Fr(1, k)
    H4k1 += sum(Fr(1, 4*k+j) for j in range(4))
S_a = mp.mpf(S.numerator)/mp.mpf(S.denominator)
target = -mp.pi**2/4
print("partial sum (60 terms, exact rational -> 80 digits):")
print("   ", mp.nstr(S_a, 60))
print("-pi^2/4:")
print("   ", mp.nstr(target, 60))
check("exact partial sum agrees with -pi^2/4 to 50 digits", abs(S_a-target) < mp.mpf(10)**-50,
      "|difference| = " + mp.nstr(abs(S_a-target), 3))
check("last term used is below 1e-100", abs(tk) < Fr(1, 10**100), "|term_60| = " + mp.nstr(mp.mpf(abs(tk).numerator)/abs(tk).denominator, 3))

# (b) independent floating-point evaluation with mpmath special functions
S_b = mp.fsum((mp.mpf(415*k*k-343*k+62)*(mp.harmonic(4*k-1)-mp.harmonic(k-1)) - mp.mpf(581*k*k-229*k-6)/(4*k))
              / (k*(3*k-1)*(3*k-2)*mp.mpf(-8)**k*mp.binomial(4*k, k)) for k in range(1, K+1))
check("mpmath evaluation agrees with -pi^2/4 to 50 digits", abs(S_b-target) < mp.mpf(10)**-50,
      "|difference| = " + mp.nstr(abs(S_b-target), 3))

# Context: the harmonic-free identity that motivated the conjecture (Sun's eq. (1.6)), value -3 log 2.
S_c = mp.fsum(mp.mpf(415*k*k-343*k+62)/(k*(3*k-1)*(3*k-2)*mp.mpf(-8)**k*mp.binomial(4*k, k)) for k in range(1, K+1))
check("context: harmonic-free companion series equals -3 log 2 to 50 digits", abs(S_c+3*mp.log(2)) < mp.mpf(10)**-50,
      "|difference| = " + mp.nstr(abs(S_c+3*mp.log(2)), 3))

print("verify_conjecture.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
