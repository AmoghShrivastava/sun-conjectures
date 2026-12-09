#!/usr/bin/env python3
"""
verify_cm.py -- the CM evaluations of Section 5 of the paper, with certified ball arithmetic (Arb via
python-flint, 400 bits) for every numerical decision and exact algebra (sympy) for every value.

  (a) level 10, tau0 = (1+i)/2            ->  theta H_A + (1/3) H_A = 5/(6 pi)             at X0 = -1/20
  (b) level 6,  tau0 = (1+i)/2            ->  theta H_B + ((3-sqrt3)/6) H_B = (3+sqrt3)/(3 pi)  at X0 = (2-sqrt3)/8
  (c) level 10, tau0 = (5+i sqrt15)/10    ->  theta H_A + (2/5) H_A = 3 sqrt3/(5 pi)      at X0 = -1/9  (analytic continuation)

What is certified:
  * exact matrix facts about the CM points (fixed by [[1,-1],[2,-1]], tau0 = W_5(tau1), ...);
  * root selection: the true value t(tau0) lies in a ball of radius < 1e-60 on which exactly one irreducible
    factor of the relevant polynomial can vanish, and that ball contains exactly one real root of that factor;
  * all hypotheses of the implicit differentiation in (c) (Psi_a != 0, da/db != 0, G(a) G(b) != 0, Z != 0);
  * (Lemma 5.2) the continuation paths tau = 1/2 + iy stay inside the domains where H is single valued: rigorous enclosures
    of X(1/2+iy) for ALL y >= Im(tau0), by subdivision of s = exp(-2 pi y) in [0, s0] and interval evaluation.
Requires: sympy, python-flint.  Exit status is nonzero on any failure.
"""
import math
import sympy as sp
from flint import arb, ctx
from common import check, finish, LEVEL, R5, PSI, MU5, T, T1

ctx.prec = 400
PI = arb.pi()

def upper(q):
    """a ball slightly larger than an upper bound for |q|"""
    return arb(float(abs(q).upper())*1.0000001)
def Eprod(q, M=60):
    """prod_{n>=1} (1-q^n) for a real ball q with |q| < 1/2; tail: |log prod_{n>M}| <= s^(M+1)/(1-s)^2, s >= |q|."""
    s = upper(q); r = arb(1); qn = arb(1)
    for n in range(1, M + 1):
        qn = qn*q; r = r*(1 - qn)
    eps = s**(M + 1)/(1 - s)**2
    return r*(arb(0, 1)*eps).exp()
def E2f(q, M=60):
    """E2 = 1 - 24 sum n q^n/(1-q^n); tail <= 24 (M+1) s^(M+1)/(1-s)^3."""
    s = upper(q); r = arb(1); qn = arb(1)
    for n in range(1, M + 1):
        qn = qn*q; r = r - 24*n*qn/(1 - qn)
    return r + arb(0, 1)*(24*(M + 1)*s**(M + 1)/(1 - s)**3)
def t10f(q): return q*Eprod(q**2)*Eprod(q**10)**3/(Eprod(q)**3*Eprod(q**5))
def t6f(q):  return q*Eprod(q**2)*Eprod(q**6)**5/(Eprod(q)**5*Eprod(q**3))
def Z10f(q): return (-E2f(q) - 2*E2f(q**2) + 5*E2f(q**5) + 10*E2f(q**10))/12
def Z6f(q):  return (E2f(q) - 4*E2f(q**2) - 3*E2f(q**3) + 12*E2f(q**6))/6
def aev(expr, var, ball):
    """rational function with rational coefficients at a ball"""
    n, d = sp.fraction(sp.together(expr))
    def pe(P):
        r = arb(0)
        for c in sp.Poly(P, var).all_coeffs(): r = r*ball + arb(int(c.p))/int(c.q)
        return r
    return pe(n)/pe(d)
def alg_ball(e):
    """ball containing a real algebraic number given as a sympy expression (150 digits, radius 1e-140)"""
    return arb(str(sp.N(e, 150))) + arb(0, 1e-140)
def select_root(poly, ball, label):
    """`poly` in Q[t] vanishes at a real number known to lie in `ball`.  Certify which root it is."""
    cand = [f for f, m in sp.factor_list(sp.Poly(poly, T).as_expr())[1] if aev(f, T, ball).contains(0)]
    nfac = len(sp.factor_list(sp.Poly(poly, T).as_expr())[1])
    if not check("%s: exactly one of the %d irreducible factors can vanish on the ball (radius %s)" % (label, nfac, ball.rad().str(3)), len(cand) == 1, cand[0] if len(cand) == 1 else cand):
        finish("verify_cm.py")
    f = cand[0]
    roots = [r for r in sp.Poly(f, T).all_roots() if r.is_real]
    inside = [r for r in roots if ball.overlaps(alg_ball(r))]
    if not check("%s: the ball contains exactly one real root of that factor" % label, len(inside) == 1, inside[0] if len(inside) == 1 else inside):
        finish("verify_cm.py")
    return inside[0]
def alg(expr, t0): return sp.radsimp(sp.simplify(expr.subs(T, t0)))
def same(a, b): return sp.simplify(sp.radsimp(a - b)) == 0

print("verify_cm.py: CM evaluations with ball arithmetic (%d bits) and exact algebra" % ctx.prec)
# ------------------------------------------------------------------ exact facts about the CM points
I = sp.I
mob = lambda g, tau: sp.simplify((g[0]*tau + g[1])/(g[2]*tau + g[3]))
gam = (1, -1, 2, -1); tau_i = (1 + I)/2
check("tau0 = (1+i)/2 is fixed by [[1,-1],[2,-1]] in SL2(Z), with (2 tau0 - 1)^2 = -1  (=> E2*(tau0) = 0, E2(tau0) = 6/pi)",
      sp.simplify(mob(gam, tau_i) - tau_i) == 0 and sp.expand((2*tau_i - 1)**2) == -1)
check("tau0 = (1+i)/2 is SL2(Z)-equivalent to i:  -1/(tau0 - 1) - 1 = i  (=> j(tau0) = 1728)", sp.simplify(-1/(tau_i - 1) - 1 - I) == 0)
tau0 = (5 + I*sp.sqrt(15))/10; tau1 = sp.simplify((tau0 + 1)/3)
check("tau0 = (5+i sqrt15)/10, tau1 = (tau0+1)/3:  W_5(tau1) = tau0 for W_5 = [[5,-3],[10,-5]]", sp.simplify(mob((5, -3, 10, -5), tau1) - tau0) == 0)
om = 5*tau0 - 2
check("tau1 = g(5 tau0 - 2) for g = [[1,-1],[2,-1]], with (2(5 tau0 - 2) - 1)^2 = -15  (=> E2*(tau1) = -15 E2*(5 tau0))",
      sp.simplify(mob(gam, om) - tau1) == 0 and sp.expand((2*om - 1)**2) == -15)
check("Im(tau1) = Im(tau0)/3 and Re(tau0) = Re(tau1) = 1/2", sp.im(tau1) == sp.im(tau0)/3 and sp.re(tau0) == sp.Rational(1, 2) and sp.re(tau1) == sp.Rational(1, 2))

# ------------------------------------------------------------------ (a), (b)
q0 = -(-PI).exp()          # q(tau0) = exp(2 pi i (1+i)/2) = -exp(-pi)
E2b = E2f(q0)
check("ball check: E2((1+i)/2) - 6/pi contains 0", (E2b - 6/PI).contains(0), "radius %s" % (E2b - 6/PI).rad().str(3))
expected = {10: dict(t0=(-3 + sp.sqrt(5))/20, X0=sp.Rational(-1, 20), W0=sp.Rational(6, 5), lam=sp.Rational(1, 3), rho=sp.Rational(5, 6)),
            6: dict(t0=(-3 + sp.sqrt(3))/36, X0=(2 - sp.sqrt(3))/8, W0=(3 - sp.sqrt(3))/2, lam=(3 - sp.sqrt(3))/6, rho=(3 + sp.sqrt(3))/3)}
for N, tf, Zf in ((10, t10f, Z10f), (6, t6f, Z6f)):
    L = LEVEL[N]; ex = expected[N]; tag = "(%s) level %d, tau0=(1+i)/2: " % ('a' if N == 10 else 'b', N)
    tb = tf(q0)
    t0 = select_root(sp.expand(L['Nj'] - 1728*T*L['Dj']), tb, tag + "t(tau0) as a root of Nj - 1728 t Dj")
    check(tag + "t(tau0) = %s" % ex['t0'], same(t0, ex['t0']))
    X0 = alg(L['X'], t0); W0 = alg(L['W'], t0); R0 = alg(L['R'], t0)
    lam = sp.radsimp(sp.simplify(-R0/W0)); rho = sp.radsimp(sp.simplify(1/W0))        # 1/(2 pi y W0) with y = 1/2
    check(tag + "X0 = %s" % ex['X0'], same(X0, ex['X0']))
    check(tag + "W0 = %s (nonzero)" % ex['W0'], same(W0, ex['W0']) and W0 != 0)
    check(tag + "lambda = -R0/W0 = %s" % ex['lam'], same(lam, ex['lam']), "R0 = %s" % R0)
    check(tag + "1/(2 y W0) = %s, i.e. theta H + lambda H = (%s)/pi at X0" % (ex['rho'], ex['rho']), same(rho, ex['rho']))
    Zb = Zf(q0)
    check(tag + "ball check: Z(tau0) is nonzero", not Zb.contains(0), Zb.str(25))
    # end-to-end ball check of (4.14): (E2/6 + Z R)/W + lambda Z - rho/pi contains 0
    val = (E2b/6 + Zb*aev(L['R'], T, tb))/aev(L['W'], T, tb) + alg_ball(lam)*Zb - alg_ball(rho)/PI
    check(tag + "ball check: (E2/6 + Z R(t))/W(t) + lambda Z - rho/pi contains 0", val.contains(0), "radius %s" % val.rad().str(3))

# ------------------------------------------------------------------ (c)
tag = "(c) level 10, tau0=(5+i sqrt15)/10: "
L = LEVEL[10]; G10, R10, X10, W10 = L['G'], L['R'], L['X'], L['W']
s15 = arb(15).sqrt()
qa = -(-PI*s15/5).exp(); qb = -(-PI*s15/15).exp()        # q(tau0), q(tau1)
ta = t10f(qa); tb1 = t10f(qb)
d = tb1 - aev(MU5, T, ta)
check(tag + "ball check: t(tau1) - mu5(t(tau0)) contains 0", d.contains(0), "radius %s" % d.rad().str(3))
one = sp.numer(sp.together(PSI.subs({T: MU5, T1: T}, simultaneous=True)))
print("      numerator of Psi(mu5(t), t) = %s" % sp.factor(one))
t0 = select_root(one, ta, tag + "t(tau0) as a root of Psi(mu5(t), t)")
check(tag + "t(tau0) = (-5+sqrt5)/40", same(t0, (-5 + sp.sqrt(5))/40))
a, b = sp.symbols('a b')
P = PSI.subs({T: a, T1: b}, simultaneous=True)             # P(a,b) = 0 with a = t(sigma), b = t(3 sigma)
Pa, Pb = sp.diff(P, a), sp.diff(P, b)
sg = -Pb/Pa                                                # da/db
sgb = sp.diff(sg, b) + sp.diff(sg, a)*sg                   # d^2a/db^2 along the curve
Gf = lambda v: G10.subs(T, v); Rf = lambda v: R10.subs(T, v)
m = Gf(a)/(3*Gf(b)*sg)                                     # Z(3 sigma)/Z(sigma)
dlogm = sp.diff(G10, T).subs(T, a)/Gf(a)*sg - sp.diff(G10, T).subs(T, b)/Gf(b) - sgb/sg
kap = 3*Gf(b)*dlogm - 3*Rf(b) + Rf(a)/m - R5.subs(T, b)/2
a0 = sp.radsimp(sp.simplify(MU5.subs(T, t0)))
pt = {a: a0, b: t0}
exv = lambda e: sp.radsimp(sp.simplify(e.subs(pt)))
check(tag + "a = t(tau1) = mu5(t(tau0)) = (-5-sqrt5)/40 and Psi(a,b) = 0 exactly", same(a0, (-5 - sp.sqrt(5))/40) and exv(P) == 0)
Pa0, sg0 = exv(Pa), exv(sg)
check(tag + "Psi_a(a,b) = 3(1+sqrt5)/640 != 0 and da/db = (3-sqrt5)/2 != 0", same(Pa0, 3*(1 + sp.sqrt(5))/640) and same(sg0, (3 - sp.sqrt(5))/2))
Ga, Gb = exv(Gf(a)), exv(Gf(b))
check(tag + "G(a), G(b) finite and nonzero", Ga.is_finite and Gb.is_finite and Ga != 0 and Gb != 0, "G(a) = %s, G(b) = %s" % (Ga, Gb))
m0 = exv(m); k0 = exv(kap)
check(tag + "m = Z(tau0)/Z(tau1) = 1/3 exactly", m0 == sp.Rational(1, 3))
check(tag + "kappa = E2*(tau0)/Z(tau0) = (2 sqrt5 - 4)/3 exactly", same(k0, (2*sp.sqrt(5) - 4)/3))
X0 = alg(X10, t0); W0 = alg(W10, t0); R0 = alg(R10, t0)
lam = sp.radsimp(sp.simplify(-(k0/6 + R0)/W0)); y = sp.sqrt(15)/10
rho = sp.radsimp(sp.simplify(1/(2*y*W0)))
check(tag + "X0 = -1/9", X0 == sp.Rational(-1, 9))
check(tag + "W0 = 5 sqrt5/9, R0 = 2/9 - sqrt5/3", same(W0, 5*sp.sqrt(5)/9) and same(R0, sp.Rational(2, 9) - sp.sqrt(5)/3))
check(tag + "lambda = -(kappa/6 + R0)/W0 = 2/5", lam == sp.Rational(2, 5))
check(tag + "1/(2 y W0) = 3 sqrt3/5, i.e. theta H + (2/5) H = 3 sqrt3/(5 pi) at X0 = -1/9", same(rho, 3*sp.sqrt(3)/5))
Za = Z10f(qa); Zb = Z10f(qb)
check(tag + "ball check: Z(tau0), Z(tau1) nonzero", not Za.contains(0) and not Zb.contains(0), "Z(tau0) = %s, Z(tau1) = %s" % (Za.str(15), Zb.str(15)))
check(tag + "ball check: 3 Z(tau0)/Z(tau1) - 1 contains 0", (3*Za/Zb - 1).contains(0), "radius %s" % (3*Za/Zb - 1).rad().str(3))
E2a = E2f(qa)
kn = (E2a - 3/(PI*s15/10))/Za
check(tag + "ball check: (E2(tau0) - 3/(pi y))/Z(tau0) - (2 sqrt5-4)/3 contains 0", (kn - alg_ball(k0)).contains(0), "radius %s" % (kn - alg_ball(k0)).rad().str(3))
val = (E2a/6 + Za*aev(R10, T, ta))/aev(W10, T, ta) + alg_ball(lam)*Za - alg_ball(rho)/PI
check(tag + "ball check: (E2/6 + Z R(t))/W(t) + (2/5) Z - 3 sqrt3/(5 pi) contains 0", val.contains(0), "radius %s" % val.rad().str(3))

# ------------------------------------------------------------------ continuation paths
print("      path enclosures along tau = 1/2 + iy  (q = -s, s = exp(-2 pi y))")
ctx.prec = 80
def enclose(tf, X, s0, nsub, lo, hi, label):
    mn = None; mx = None; fin = True
    for i in range(nsub):
        s = arb((2*i + 1)*s0/(2*nsub), s0/(2*nsub)*1.0000001)
        xb = aev(X, T, tf(-s))
        if not xb.is_finite():
            fin = False; break
        l = float(xb.lower()); u = float(xb.upper())
        mn = l if mn is None else min(mn, l); mx = u if mx is None else max(mx, u)
    # outward rounding of the printed floats is irrelevant: the comparison below is between floats obtained from
    # arb.lower()/arb.upper(), which are rigorous bounds
    check(label, fin and mn > lo and mx < hi, "s in [0, %.6f], %d subintervals: X in [%.6g, %.6g]; required: inside (%s, %s)" % (s0, nsub, mn, mx, lo, hi))
enclose(t10f, X10, math.exp(-math.pi*math.sqrt(15)/5)*1.000001, 4000, -0.1113, 0.0001,
        "(c) path: level 10, -0.1113 < X(1/2+iy) < 0.0001 (inside (-1/4, 1/16)) for all y >= sqrt15/10")
enclose(t10f, X10, math.exp(-math.pi)*1.000001, 2000, -0.0501, 0.0001,
        "(a) path: level 10, -0.0501 < X(1/2+iy) < 0.0001 (inside |X| < 1/16) for all y >= 1/2")
enclose(t6f, LEVEL[6]['X'], math.exp(-math.pi)*1.000001, 2000, -0.0001, 0.0336,
        "(b) path: level 6, -0.0001 < X(1/2+iy) < 0.0336 (inside |X| < 1/16) for all y >= 1/2")
finish("verify_cm.py")
