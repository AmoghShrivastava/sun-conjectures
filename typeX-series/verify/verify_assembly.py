#!/usr/bin/env python3
"""
verify_assembly.py -- Section 6 of the paper: exact assembly of (X1), (X2), (X3) from
Theorems 2.3/2.4 ((T), (S)) and Theorem 5.1 (theta H + lambda H = rho/pi at X0), and the elementary
facts about the parameter segments used in Section 3.5 (convergence, analyticity, positivity of radicands).
Everything here is exact (sympy); real-root counts use Sturm sequences.
Requires: sympy.  Exit status is nonzero on any failure.
"""
import sympy as sp
from common import check, finish, curve, p

H, tH = sp.symbols('H thH'); pi = sp.pi; s3 = sp.sqrt(3)
rs = lambda e: sp.radsimp(sp.simplify(e))
print("verify_assembly.py: exact assembly of the three series")

# ---------------------------------------------------------------- Sun's parameters -> points of the curves
def legendre_params(b, c, bs, cs, m):
    """C(2k,k) T_k(b,c) T_2k(bs,cs)/m^k = C(2k,k) P_k(x) P_2k(y) z^k with x = b/sqrt(d), y^2 = bs^2/ds, z = sqrt(d) ds/m."""
    d = b*b - 4*c; ds = bs*bs - 4*cs
    return sp.Rational(b)/sp.sqrt(d), sp.Rational(bs*bs, ds), sp.sqrt(d)*ds/sp.Integer(m)
A = curve('A'); B = curve('B')
def on_curve(cv, val): return tuple(rs(cv[n].subs(p, val)) for n in ('x', 'Y', 'z'))
X0 = (2 - s3)/8
x1 = legendre_params(1, -12, 8, -3, 76**2); x2 = legendre_params(8, -9, 7, -9, -85**2); x3 = legendre_params(19, -20, 9, -5, -202**2)
check("(X3): (x, y^2, z) = (19/21, 81/101, -21/404) = point eps = 1/20 of curve A", x3 == (sp.Rational(19, 21), sp.Rational(81, 101), sp.Rational(-21, 404)) and on_curve(A, sp.Rational(1, 20)) == x3)
check("(X2): (x, y^2, z) = (4/5, 49/85, -2/17) = point eps = 1/9 of curve A", x2 == (sp.Rational(4, 5), sp.Rational(49, 85), sp.Rational(-2, 17)) and on_curve(A, sp.Rational(1, 9)) == x2)
ptB = on_curve(B, X0)
check("(X1): (x, y^2, z) = (1/7, 16/19, 7/76), and (-x, y^2, -z) = point X = (2-sqrt3)/8 of curve B", x1 == (sp.Rational(1, 7), sp.Rational(16, 19), sp.Rational(7, 76)) and ptB == (-x1[0], x1[1], -x1[2]), ptB)
n = sp.Symbol('n', positive=True)
check("curve A at eps = 1/n: x = (n-1)/(n+1), y^2 = (n-2)^2/(n^2+4), z = -(n+1)/(n^2+4)",
      all(sp.cancel(A[nm].subs(p, 1/n) - v) == 0 for nm, v in (('x', (n - 1)/(n + 1)), ('Y', (n - 2)**2/(n**2 + 4)), ('z', -(n + 1)/(n**2 + 4)))))

# ---------------------------------------------------------------- assembly
def assemble(cv, val, a1, a0, lam, rho, target, name):
    rt = sp.sqrt(rs(cv['A2'].subs(p, val)))
    c0, c1, den = [cv[nm].subs(p, val) for nm in ('c0', 'c1', 'den')]
    F = rt*H; F1 = rt*(c0*H + c1*tH)/den
    comb = sp.expand(rs(a1*F1 + a0*F))
    cH = rs(comb.coeff(H)); cT = rs(comb.coeff(tH))
    check("(%s): %d F_1 + %d F is a multiple of (theta H + lambda H), lambda = %s" % (name, a1, a0, lam), sp.simplify(rs(cH - lam*cT)) == 0, "multiplier = %s" % cT)
    value = cT*rho/pi
    check("(%s): multiplier * rho/pi equals the right-hand side %s  (difference of squares is 0, both positive)" % (name, target),
          sp.simplify(sp.expand(value**2 - target**2)) == 0 and sp.N(value) > 0 and sp.N(target) > 0, "value = %s" % sp.N(value, 30))
assemble(A, sp.Rational(1, 20), 16, 3, sp.Rational(1, 3), sp.Rational(5, 6), 43*sp.sqrt(101)/(75*pi), "X3")
assemble(A, sp.Rational(1, 9), 585, 136, sp.Rational(2, 5), 3*s3/5, 85*sp.sqrt(255)/(6*pi), "X2")
assemble(B, X0, 24, 5, (3 - s3)/6, (3 + s3)/3, sp.sqrt(38*(120 + 73*s3))/(6*pi), "X1")

# ---------------------------------------------------------------- the parameter segments (Section 3.5)
half = sp.Rational(1, 2)
for nm, cv, lo, hi in (("A", A, 0, sp.Rational(1, 9)), ("A", A, 0, sp.Rational(249, 1000)), ("B", B, 0, sp.Rational(17, 500)), ("B", B, 0, sp.Rational(62, 1000))):
    x, Y, z, A2 = cv['x'], cv['Y'], cv['z'], cv['A2']
    tag = "curve %s on [0, %s]: " % (nm, hi)
    dens = sp.lcm([sp.denom(sp.together(v)) for v in (x, Y, z, A2)])
    check(tag + "x, Y, z, A2 have no poles", sp.Poly(dens, p).count_roots(lo, hi) == 0, "common denominator %s" % sp.factor(dens))
    e1 = sp.factor(sp.together(1 - x**2)); e2 = sp.factor(sp.together(1 - Y)); e3 = sp.factor(sp.together(1 + 4*z))
    print("      1 - x^2 = %s\n      1 - Y   = %s\n      1 + 4z  = %s" % (e1, e2, e3))
    def nonneg(e, strict=False):
        """sign of a rational function on [lo,hi]: numerator and denominator have no sign change in the open interval and e >= 0 at the midpoint"""
        nu, de = sp.fraction(sp.together(e))
        mid = (sp.Rational(lo) + hi)/2
        inner = sum(sp.Poly(f, p).count_roots(lo, hi) - (1 if f.subs(p, lo) == 0 else 0) - (1 if f.subs(p, hi) == 0 else 0) for f, mm in sp.factor_list(nu)[1] if mm % 2 == 1)
        okk = inner == 0 and sp.Poly(de, p).count_roots(lo, hi) == 0 and e.subs(p, mid) > 0
        if strict: okk = okk and sp.Poly(nu, p).count_roots(lo, hi) == 0
        return okk
    check(tag + "-1 <= x <= 1", nonneg(1 - x**2))
    check(tag + "0 <= Y <= 1", nonneg(1 - Y) and nonneg(Y))
    check(tag + "z <= 0 and 1 + 4z > 0, i.e. 4|z| < 1", nonneg(-z) and nonneg(1 + 4*z, strict=True))
    check(tag + "the radicand A2 is positive", nonneg(A2, strict=True))
check("(2-sqrt3)/8 < 17/500 < 1/16", sp.N(X0) < sp.Rational(17, 500) < sp.Rational(1, 16))
check("4|z| at the three points: 8/17 (X2), 21/101 (X3), 7/19 (X1)", (4*abs(x2[2]), 4*abs(x3[2]), 4*abs(x1[2])) == (sp.Rational(8, 17), sp.Rational(21, 101), sp.Rational(7, 19)))
v = sp.Symbol('v')
check("singular points of the operators: (1-16v)(1+4v) for A, (1-4v)(1-16v) for B (coefficient of theta^3)",
      sp.expand(1 - 12*v - 64*v**2 - (1 - 16*v)*(1 + 4*v)) == 0 and sp.expand(1 - 20*v + 64*v**2 - (1 - 4*v)*(1 - 16*v)) == 0)
finish("verify_assembly.py")
