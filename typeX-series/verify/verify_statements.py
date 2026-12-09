#!/usr/bin/env python3
"""
verify_statements.py -- numerical sanity check of the three identities (X1), (X2), (X3) and of the
classical series of Theorem 5.1(a),(b) (a sanity check, NOT part of the proof).

Partial sums are computed in exact rational arithmetic (420 terms) and compared with the closed forms
at 100 significant digits; the size of the first omitted term is printed.  A check passes if
|lhs - rhs| < 10^-60.
Requires: mpmath.  Exit status is nonzero on any failure.
"""
from fractions import Fraction
from math import comb
import mpmath as mp
from common import check, finish, H_coeffs

mp.mp.dps = 100
TOL = mp.mpf(10)**(-60)

def T_list(b, c, N):
    """T_n(b,c) = [x^n](x^2+bx+c)^n for n <= N via (n+1)T_{n+1} = (2n+1) b T_n - n (b^2-4c) T_{n-1}."""
    T = [1, b]; d = b*b - 4*c
    for n in range(1, N):
        v = (2*n + 1)*b*T[n] - n*d*T[n-1]
        assert v % (n + 1) == 0
        T.append(v//(n + 1))
    return T
def T_direct(n, b, c):
    return sum(comb(n, 2*j)*comb(2*j, j)*b**(n - 2*j)*c**j for j in range(n//2 + 1))

ok = True
for (b, c) in [(1, -12), (8, -3), (8, -9), (7, -9), (19, -20), (9, -5)]:
    T = T_list(b, c, 40)
    ok &= all(T[n] == T_direct(n, b, c) for n in range(41))
check("T_n(b,c): three-term recurrence agrees with the definition (coefficient extraction) for n <= 40, all six (b,c)", ok)

def sun_sum(a1, a0, m, b1, c1, b2, c2, N=420):
    T1 = T_list(b1, c1, N); T2 = T_list(b2, c2, 2*N); s = Fraction(0)
    for k in range(N):
        s += Fraction((a1*k + a0)*comb(2*k, k)*T1[k]*T2[2*k], m**k)
    last = abs(Fraction((a1*N + a0)*comb(2*N, N)*T1[N]*T2[2*N], m**N))
    return mp.mpf(s.numerator)/s.denominator, mp.mpf(last.numerator)/last.denominator

r3 = mp.sqrt(3)
cases = [("X1", (24, 5, 76**2, 1, -12, 8, -3), mp.sqrt(38*(120 + 73*r3))/(6*mp.pi)),
         ("X2", (585, 136, -85**2, 8, -9, 7, -9), 85*mp.sqrt(255)/(6*mp.pi)),
         ("X3", (16, 3, -202**2, 19, -20, 9, -5), 43*mp.sqrt(101)/(75*mp.pi))]
for name, args, rhs in cases:
    s, last = sun_sum(*args)
    d = abs(s - rhs)
    check("(%s): |lhs - rhs| < 1e-60 with 420 exact terms" % name, d < TOL,
          "|lhs-rhs| = %s, first omitted term %s, rhs = %s" % (mp.nstr(d, 3), mp.nstr(last, 3), mp.nstr(rhs, 45)))

# Legendre form: summand = C(2k,k) P_k(x) P_2k(y) z^k with the stated (x, y^2, z)
def leg_terms(b, c, bs, cs, m, x, Y, z, K=12):
    T1 = T_list(b, c, K); T2 = T_list(bs, cs, 2*K); y = mp.sqrt(Y); good = True
    for k in range(K):
        lhs = mp.mpf(comb(2*k, k)*T1[k]*T2[2*k])/mp.mpf(m)**k
        rhs = comb(2*k, k)*mp.legendre(k, x)*mp.legendre(2*k, y)*mp.mpf(z)**k
        good &= abs(lhs - rhs) < mp.mpf(10)**(-80)*max(1, abs(lhs))
    return good
Q = mp.mpf
check("(X1) summand equals C(2k,k) P_k(1/7) P_2k(y) (7/76)^k, y^2 = 16/19  (k < 12)", leg_terms(1, -12, 8, -3, 76**2, Q(1)/7, Q(16)/19, Q(7)/76))
check("(X2) summand equals C(2k,k) P_k(4/5) P_2k(y) (-2/17)^k, y^2 = 49/85  (k < 12)", leg_terms(8, -9, 7, -9, -85**2, Q(4)/5, Q(49)/85, Q(-2)/17))
check("(X3) summand equals C(2k,k) P_k(19/21) P_2k(y) (-21/404)^k, y^2 = 81/101  (k < 12)", leg_terms(19, -20, 9, -5, -202**2, Q(19)/21, Q(81)/101, Q(-21)/404))

# reduced identities (Theorem 5.1 (a), (b)); H_A, H_B defined by the recurrences of the operators
a = H_coeffs('A', 700); d = H_coeffs('B', 500)
s = sum(mp.mpf(an)*(3*n + 1)*mp.mpf(-1)**n/mp.mpf(20)**n for n, an in enumerate(a))
check("Theorem 5.1(a): sum a_n (3n+1) (-1/20)^n = 5/(2 pi)   (700 terms)", abs(s - 5/(2*mp.pi)) < TOL, mp.nstr(abs(s - 5/(2*mp.pi)), 3))
X0 = (2 - r3)/8
s = sum(mp.mpf(dn)*(n + (3 - r3)/6)*X0**n for n, dn in enumerate(d))
check("Theorem 5.1(b): sum d_n (n + (3-sqrt3)/6) ((2-sqrt3)/8)^n = (3+sqrt3)/(3 pi)   (500 terms)", abs(s - (3 + r3)/(3*mp.pi)) < TOL, mp.nstr(abs(s - (3 + r3)/(3*mp.pi)), 3))
finish("verify_statements.py")
