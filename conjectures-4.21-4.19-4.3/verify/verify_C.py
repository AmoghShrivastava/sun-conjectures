#!/usr/bin/env python3
"""
verify_C.py -- checks for Section 6 of the paper: Theorem C = Sun's Conjecture 4.3(i), eq. (4.8)
(arXiv:2307.03086v10):
   sum_{k>=0} C(4k,k)[(11k^2+8k+1)(H2_{2k} + (3/4)H2_k) + (4k+1)/(2k+1)] / ((3k+1)(3k+2)16^k) = pi^2/6.
  * exact: Taylor coefficients of the Fuss-Catalan series G = 1 + xG^4, of G^2 and of F; the rational
    identities of the proof; the algebra of nu (nu^3+nu^2+nu = 1) and the five instances (r1)-(r5) of
    the five-term relation, in exact arithmetic in Q(nu); a symbolic proof of Rogers' five-term relation
    by differentiation;
  * numerics (45 digits): every intermediate equality, the dilogarithm identity
        10 Li2(nu) + 14 Li2(-nu) + 6 Li2(-nu^2) - 4 Li2(-nu^4) = -pi^2/6,
    and the two identities of L. Lewin (J. Austral. Math. Soc. A 33 (1982), eqs (100b), (100c)) from
    which it follows.
Requires: sympy, mpmath.  Prints PASS/FAIL lines, exits nonzero on failure.
"""
import sys
import collections
from fractions import Fraction as Fr
from math import comb
import sympy as sp
import mpmath as mp

ok = True
def check(name, cond, info=""):
    global ok
    cond = bool(cond); ok &= cond
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""), flush=True)
def zero(e): return sp.simplify(sp.expand(sp.numer(sp.together(e)))) == 0

R = sp.Rational
g, G, x, k, v = sp.symbols('g G x k v')

print("== generating functions (exact)")
N = 40
def mul(a, b):
    c = [Fr(0)]*(N+1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if i+j > N: break
                c[i+j] += ai*bj
    return c
Gc = [Fr(1)] + [Fr(0)]*N
for _ in range(N+1):
    G2c = mul(Gc, Gc); G4c = mul(G2c, G2c)
    Gc = [Fr(1)] + G4c[:N]
G2c = mul(Gc, Gc)
check("power series solution of G = 1 + x G^4: [x^k]G = C(4k,k)/(3k+1), k <= 40", all(Gc[j] == Fr(comb(4*j, j), 3*j+1) for j in range(N+1)))
check("[x^k]G^2/2 = (4k+1)C(4k,k)/((3k+1)(3k+2)) = C(4k+2,k)/(4k+2), k <= 40",
      all(G2c[j]/2 == Fr((4*j+1)*comb(4*j, j), (3*j+1)*(3*j+2)) == Fr(comb(4*j+2, j), 4*j+2) for j in range(N+1)))
xG = (G-1)/G**4; Gp = 1/sp.diff(xG, G)
check("G' = G^4/(1-4xG^3);  sum C(4k,k)x^k = 3xG' + G = G/(4-3G);  dx/dG = (4-3G)/G^5",
      zero(Gp - G**4/(1-4*xG*G**3)) and zero(3*xG*Gp + G - G/(4-3*G)) and zero(sp.diff(xG, G) - (4-3*G)/G**5))
check("partial fractions: (4k+1)/((3k+1)(3k+2)) = -(1/3)/(3k+1) + (5/3)/(3k+2);  (11k^2+8k+1)/((3k+1)(3k+2)) = 11/9 - (4/9)/(3k+1) - (5/9)/(3k+2)",
      zero((4*k+1)/((3*k+1)*(3*k+2)) - (-R(1, 3)/(3*k+1) + R(5, 3)/(3*k+2)))
      and zero((11*k**2+8*k+1)/((3*k+1)*(3*k+2)) - (R(11, 9) - R(4, 9)/(3*k+1) - R(5, 9)/(3*k+2))))
S2 = (3*G**2 + 2*G)/10
F = R(11, 9)*G/(4-3*G) - R(4, 9)*G - R(5, 9)*S2
check("sum C(4k,k)x^k/(3k+2) = (3G^2+2G)/10;  (6.2): F = (11/9)G/(4-3G) - (5/9)G - G^2/6",
      zero(G**2/2 - (-G/3 + R(5, 3)*S2)) and zero(F - (R(11, 9)*G/(4-3*G) - R(5, 9)*G - G**2/6)))
Gs = sum(sp.Rational(Gc[j].numerator, Gc[j].denominator)*x**j for j in range(15))
Fser = sp.series(F.subs(G, Gs), x, 0, 15).removeO()
check("Taylor coefficients of F: (11k^2+8k+1)C(4k,k)/((3k+1)(3k+2)), k < 15",
      all(sp.Poly(Fser, x).coeff_monomial(x**j) == R((11*j*j+8*j+1)*comb(4*j, j), (3*j+1)*(3*j+2)) for j in range(15)))

print("== parametrisation and rational identities (exact)")
tau = 4*g/(1+g**2)**2; cub = g**3 + g**2 + 3*g - 1
check("x = (G-1)/G^4 at G = 1+g^2 equals tau^2/16;  tau' = 4(1-3g^2)/(1+g^2)^3;  (1+g^2)^2 - 4g = (g-1)(g^3+g^2+3g-1)",
      zero(xG.subs(G, 1+g**2) - tau**2/16) and zero(sp.diff(tau, g) - 4*(1-3*g**2)/(1+g**2)**3) and sp.expand((1+g**2)**2 - 4*g - (g-1)*cub) == 0)
check("Lemma 6.1 ingredients: xi(4/3) = 27/256;  cubic is increasing, < 0 at 0 and > 0 at 1/sqrt3;  1/16 < 27/256",
      xG.subs(G, R(4, 3)) == R(27, 256) and sp.Poly(sp.diff(cub, g), g).discriminant() < 0 and cub.subs(g, 0) < 0
      and sp.simplify(cub.subs(g, 1/sp.sqrt(3))) > 0 and R(1, 16) < R(27, 256))
Ft = F.subs(G, 1+g**2)
check("(6.3): 1 - F~ = (g^3-g^2+3g+1)(g^3+g^2+3g-1)/(2(3g^2-1))  (so F(1/16) = 1)", zero(1 - Ft - (g**3-g**2+3*g+1)*cub/(2*(3*g**2-1))))
om = -(1-Ft)*sp.diff(tau, g)*(1+4*tau)/(1-tau**2)
check("(6.4): w = -(1-F~) tau' (1+4tau)/(1-tau^2) = 2 + 10/(g-1) + 6/(g+1) - 16g/(1+g^2)", zero(om - (2 + 10/(g-1) + 6/(g+1) - 16*g/(1+g**2))))
check("(6.5): d/dg[(1/2)(1+g^2)^2 tau - 8g + 8 arctan g] = (1/2)(1+g^2)^2 tau';  (1/2)(1+g^2)^2 tau = 2g",
      zero(sp.diff((1+g**2)**2*tau/2 - 8*g + 8*sp.atan(g), g) - (1+g**2)**2*sp.diff(tau, g)/2) and zero((1+g**2)**2*tau/2 - 2*g))
check("dlog tau = (1/g - 4g/(1+g^2)) dg;  int 2g(1/g - 4g/(1+g^2)) dg = -6g + 8 arctan g",
      zero(sp.diff(tau, g)/tau - (1/g - 4*g/(1+g**2))) and zero(sp.diff(-6*g + 8*sp.atan(g), g) - 2*g*(1/g - 4*g/(1+g**2))))
V = 2*g/(1+g**2)
check("(6.7): 1-V = (1-g)^2/(1+g^2), 1+V = (1+g)^2/(1+g^2), tau = V^2/g", zero(1-V - (1-g)**2/(1+g**2)) and zero(1+V - (1+g)**2/(1+g**2)) and zero(tau - V**2/g))

print("== algebra of nu and the five-term relations (exact, in Q(nu))")
pv = sp.Poly(v**3 + v**2 + v - 1, v)
def red(e_):
    n_, d_ = sp.fraction(sp.together(e_)); n_ = sp.Poly(n_, v); d_ = sp.Poly(d_, v)
    return (n_*sp.invert(d_, pv)).rem(pv)
eq = lambda a, b: red(a - b).is_zero
check("nu^3+nu^2+nu-1 is irreducible over Q;  g_0 = nu^2 is a root of g^3+g^2+3g-1;  V(nu^2) = nu;  nu^4-2nu+1 = (nu-1)(nu^3+nu^2+nu-1)",
      pv.is_irreducible and eq(cub.subs(g, v**2), 0) and eq(V.subs(g, v**2), v) and sp.expand(v**4 - 2*v + 1 - (v-1)*pv.as_expr()) == 0)
rel = [(1-v, v**2*(1+v)), (1-v**2, v**2*(1+v)**2), (1-v**3, v*(1+v)), (1-v**4, v**3*(1+v)**4), (2, v*(1+v)**3),
       (1+v**2, 2/(1+v)), (1+v**4, 2*v), (1-v/(1+v)**2, 1/(v*(1+v)**2)), (1-v**2/(1+v)**3, 1/(v**2*(1+v)**3))]
check("(6.12): the nine relations for nu", all(eq(a, b) for a, b in rel))
x2 = v/(1+v); x3 = v**2/(1+v**2); x4 = v**4/(1+v**4)
check("x_3 = nu^2/(1+nu^2) = (1-nu)/2 = nu/(1+nu)^2;  x_4 = nu^4/(1+nu^4) = nu^3/2 = nu^2/(1+nu)^3",
      eq(x3, (1-v)/2) and eq(x3, v/(1+v)**2) and eq(x4, v**3/2) and eq(x4, v**2/(1+v)**3))
a, b = sp.symbols('a b')
check("log-products cancel: 10(-a(2a+b)/2) + 14(-ab/2) + 6(-(2a)(a+2b)/2) - 4(-(4a)(2a+3b)/2) = 0",
      sp.expand(10*(-a*(2*a+b)/2) + 14*(-a*b/2) + 6*(-(2*a)*(a+2*b)/2) - 4*(-(4*a)*(2*a+3*b)/2)) == 0)
names = {'nu': v, '1-nu': 1-v, 'nu^2': v**2, 'nu^3': v**3, 'nu^4': v**4, 'x2': x2, 'x3': x3, 'x4': x4, '1/2': R(1, 2)}
def name(e_):
    r_ = [n_ for n_, val in names.items() if eq(e_, val)]
    assert len(r_) == 1, e_
    return r_[0]
vnum = float(sp.nsolve(v**3 + v**2 + v - 1, v, 0.54))
rels = []; in01 = True
for (X_, Y_) in [(x3, x2), (v**2, v**2), (x2, 1-v), (R(1, 2), v**3), (v, v**2)]:
    in01 &= all(0 < float(sp.sympify(z_).subs(v, vnum)) < 1 for z_ in (X_, Y_))
    c = collections.Counter()
    c[name(X_)] += 1; c[name(Y_)] += 1
    out = [name(z_) for z_ in (X_*Y_, X_*(1-Y_)/(1-X_*Y_), Y_*(1-X_)/(1-X_*Y_))]
    for n_ in out: c[n_] -= 1
    rels.append(c)
    print("      L(%s) + L(%s) = L(%s) + L(%s) + L(%s)" % (name(X_), name(Y_), *out))
tot = collections.Counter()
for cc, r_ in zip([-14, -10, 12, 10, 6], rels):
    for n_, m_ in r_.items(): tot[n_] += cc*m_
tot = {n_: m_ for n_, m_ in tot.items() if m_}
check("(r1)-(r5): all arguments in (0,1) and identified exactly;  -14 r1 - 10 r2 + 12 r3 + 10 r4 + 6 r5 = 6L(nu) - 4L(1-nu) - 14L(x2) - 6L(x3) + 4L(x4) + 10L(1/2)",
      in01 and tot == {'nu': 6, '1-nu': -4, 'x2': -14, 'x3': -6, 'x4': 4, '1/2': 10}, str(tot))
check("constant: (4/6 - 10/12) pi^2 = -pi^2/6", R(4, 6) - R(10, 12) == -R(1, 6))
X, Y, lx, l1x, ly, l1y, l1xy = sp.symbols('X Y lx l1x ly l1y l1xy')
A5 = [(X, lx, l1x), (Y, ly, l1y), (X*Y, lx+ly, l1xy), (X*(1-Y)/(1-X*Y), lx+l1y-l1xy, l1x-l1xy), (Y*(1-X)/(1-X*Y), ly+l1x-l1xy, l1y-l1xy)]
def dL(arg, la, l1a, wv): return -R(1, 2)*(l1a/arg + la/(1-arg))*sp.diff(arg, wv)
check("Rogers' five-term relation (2.3): complements 1 - x(1-y)/(1-xy) = (1-x)/(1-xy) etc.; d/dx and d/dy of (LHS - RHS) vanish identically",
      zero(1 - A5[3][0] - (1-X)/(1-X*Y)) and zero(1 - A5[4][0] - (1-Y)/(1-X*Y))
      and all(sp.simplify(sum(sg*dL(*t_, wv) for sg, t_ in zip([1, 1, -1, -1, -1], A5))) == 0 for wv in (X, Y)))

print("== numerics (45 digits)")
mp.mp.dps = 45
TOL = mp.mpf(10)**-38
def small(z): return abs(z) < TOL
ak = lambda n: mp.binomial(4*n, n)*(11*n*n+8*n+1)/((3*n+1)*(3*n+2)*mp.mpf(16)**n)
ck = lambda n: mp.binomial(4*n, n)*(4*n+1)/((2*n+1)*(3*n+1)*(3*n+2)*mp.mpf(16)**n)
H2 = lambda n: mp.zeta(2) - mp.zeta(2, n+1) if n > 0 else mp.mpf(0)
NS = 300
SP = sum(ak(n)*(H2(2*n) + 0.75*H2(n)) for n in range(NS)); SC = sum(ck(n) for n in range(NS))
check("[num] (4.8): S_P + S_C = pi^2/6;  sum a_k = 1", small(SP + SC - mp.pi**2/6) and small(sum(ak(n) for n in range(NS)) - 1),
      "S_P = %s, S_C = %s" % (mp.nstr(SP, 25), mp.nstr(SC, 25)))
g0 = mp.findroot(lambda z: z**3 + z**2 + 3*z - 1, 0.3); nu = mp.sqrt(g0)
Gf = lambda xx: sum(mp.binomial(4*n, n)*xx**n/(3*n+1) for n in range(NS))
tf = lambda z: 4*z/(1+z*z)**2
check("[num] Lemma 6.1: G(tau(g)^2/16) = 1 + g^2 at g = g_0/3, g_0/2, g_0;  tau(g_0) = 1;  nu^2 = g_0, nu^3+nu^2+nu = 1",
      all(small(Gf(tf(gg)**2/16) - (1+gg*gg)) for gg in (g0/3, g0/2, g0)) and small(tf(g0) - 1) and small(nu**3 + nu**2 + nu - 1))
check("[num] H2_n = int_0^1 (1-t^n)(-log t)/(1-t) dt, n = 1, 5", all(small(mp.quad(lambda z: (1-z**n)*(-mp.log(z))/(1-z), [0, 0.5, 1]) - H2(n)) for n in (1, 5)))
omf = lambda z: 2 + 10/(z-1) + 6/(z+1) - 16*z/(1+z*z)
gp = [0, g0/8, g0/2, g0]
check("[num] (6.4): S_P = int_0^{g_0} log tau * w dg;  (6.5): S_C = 8 arctan g_0 - 6 g_0",
      small(SP - mp.quad(lambda z: mp.log(tf(z))*omf(z), gp)) and small(SC - (8*mp.atan(g0) - 6*g0)))
Q = mp.quad(lambda z: (10*mp.log(1-z) + 6*mp.log(1+z) - 8*mp.log(1+z*z))*(1/z - 4*z/(1+z*z)), gp)
check("[num] S_P = 6 g_0 - 8 arctan g_0 - Q, i.e. (6.6): S_P + S_C = -Q", small(SP - (6*g0 - 8*mp.atan(g0) - Q)))
Li = lambda z: mp.polylog(2, z)
lhs = 10*Li(nu) + 14*Li(-nu) + 6*Li(-nu**2) - 4*Li(-nu**4)
check("[num] (6.8): Q = 10Li2(nu) + 14Li2(-nu) + 6Li2(-nu^2) - 4Li2(-nu^4);  (6.9): this equals -pi^2/6", small(Q - lhs) and small(lhs + mp.pi**2/6))
check("[num] Lewin (100b): Li2(nu^4) = 3Li2(nu^2) + 4Li2(nu) - pi^2/2 + 4 log^2 nu", small(Li(nu**4) - (3*Li(nu**2) + 4*Li(nu) - mp.pi**2/2 + 4*mp.log(nu)**2)))
check("[num] Lewin (100c): Li2(nu^8) = 4Li2(nu^4) - Li2(nu^2) - 4Li2(nu) + pi^2/3 - 2 log^2 nu", small(Li(nu**8) - (4*Li(nu**4) - Li(nu**2) - 4*Li(nu) + mp.pi**2/3 - 2*mp.log(nu)**2)))
a1, a2, a4, a8, LL, PI2 = sp.symbols('a1 a2 a4 a8 LL PI2')
lw = 10*a1 + 14*(a2/2 - a1) + 6*(a4/2 - a2) - 4*(a8/2 - a4)
lw = sp.expand(lw.subs(a8, 4*a4 - a2 - 4*a1 + PI2/3 - 2*LL).subs(a4, 3*a2 + 4*a1 - PI2/2 + 4*LL))
check("(formal) Lewin (100b), (100c) + duplication Li2(-x) = Li2(x^2)/2 - Li2(x)  ==>  LHS(6.9) = -pi^2/6", sp.expand(lw + PI2/6) == 0)
L = lambda z: Li(z) + mp.log(z)*mp.log(1-z)/2
x2n, x3n, x4n = nu/(1+nu), (1-nu)/2, nu**3/2
check("[num] (6.13): LHS(6.9) = 10L(nu) - 14L(x2) - 6L(x3) + 4L(x4) = -pi^2/6", small(lhs - (10*L(nu) - 14*L(x2n) - 6*L(x3n) + 4*L(x4n))))
vn = {'nu': nu, '1-nu': 1-nu, 'nu^2': nu**2, 'nu^3': nu**3, 'nu^4': nu**4, 'x2': x2n, 'x3': x3n, 'x4': x4n, '1/2': mp.mpf(1)/2}
check("[num] the five instances (r1)-(r5) of the five-term relation", all(small(sum(m_*L(vn[n_]) for n_, m_ in r_.items())) for r_ in rels))
check("[num] L(x) + L(1-x) = pi^2/6, L(1/2) = pi^2/12; Landen: Li2(-y) = -Li2(y/(1+y)) - log^2(1+y)/2",
      small(L(nu) + L(1-nu) - mp.pi**2/6) and small(L(mp.mpf(1)/2) - mp.pi**2/12) and small(Li(-nu) + Li(nu/(1+nu)) + mp.log(1+nu)**2/2))

print("verify_C.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
