#!/usr/bin/env python3
"""
Second, independent derivation of Sun's Conjecture 4.23 (Appendix A of paper/sun423.tex).

It differs from the proof in Section 3: the summand is split differently, the Gosper
steps are exact in the auxiliary parameter a (not only to first order), and the
Hermite reduction is carried out on different rational functions.  All intermediate
objects (q_P, q_L, U, V, W) are RE-DERIVED here from the certificates d_P, d_L, A, A2;
nothing but those four certificates is trusted.

Notation:  x = -1/8,  T_k(a) = x^k B(k+a, 3k+1),  den(k) = (3k-1)(3k-2),
           D(t) = 8 + t(1-t)^3 = -(t+1) C(t),  C(t) = t^3 - 4t^2 + 7t - 8.

Requires: sympy, mpmath.
"""
import sys
import sympy as sp
import mpmath as mp

R = sp.Rational
k, a, t, z = sp.symbols('k a t z')
ok = True
def check(name, cond, info=""):
    global ok
    ok &= bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""))
def zero(e):
    return sp.cancel(sp.together(e)) == 0

x = R(-1, 8)
P = 415*k**2 - 343*k + 62
Qs = 581*k**2 - 229*k - 6
den = (3*k-1)*(3*k-2)
P2 = 249*k**2 - 143*k + 14
Lin = 186*k - 80
# ---- certificates
Z = (3*a-5)*(3*a-2)*(3*a-1)*(3*a+1)*(3*a+2)*(3*a+4)*(3*a+5)*(3*a+8)
dP = -72*((6561*a**4+4698*a**3-1701*a**2+4842*a+720)*k - 2754*a**4 - 4212*a**3 - 2646*a**2 - 1908*a + 320)/Z
dL = -162*((7533*a**4+6642*a**3-81*a**2+5490*a+480)*k - 3240*a**4 - 5616*a**3 - 4104*a**2 - 2208*a + 560)/Z
C = t**3 - 4*t**2 + 7*t - 8
A = -2*(45*t**11-375*t**10+1365*t**9-995*t**8-9477*t**7+36183*t**6-61157*t**5+83703*t**4-123324*t**3+128236*t**2-65436*t-26656)/(5*(t+1)**3*C**3)
A2 = -2*(75*t**11-600*t**10+2100*t**9-143440*t**8+923946*t**7-2566374*t**6+3889946*t**5-3553004*t**4+2406207*t**3-1710838*t**2+973598*t-801712)/(25*(t+1)**3*C**3)

print("== exact identities")
check("(P+Q)/4 = 249k^2-143k+14 =: P2", sp.expand((P+Qs)/4 - P2) == 0)
check("(E1) P2/(k den) = 7/k + (186k-80)/den", zero(P2/(k*den) - 7/k - Lin/den))
quart = (4*k+a)*(4*k+a-1)*(4*k+a-2)*(4*k+a-3)
ratio = x*(k+a)*(3*k+3)*(3*k+2)*(3*k+1)/((4*k+a+4)*(4*k+a+3)*(4*k+a+2)*(4*k+a+1))
Tsym = lambda kk: x**kk*sp.gamma(kk+a)*sp.gamma(3*kk+1)/sp.gamma(4*kk+a+1)
check("(E2) T_{k+1}(a)/T_k(a) = x(k+a)(3k+3)(3k+2)(3k+1)/((4k+a+4)...(4k+a+1))",
      sp.simplify(sp.gammasimp(Tsym(k+1)/Tsym(k)) - ratio) == 0)
cert = {}
for name, numr, d in [('P', P, dP), ('L', Lin, dL)]:
    g = d*quart/den
    q = sp.cancel(numr/den - (g.subs(k, k+1)*ratio - g))
    good = (not sp.fraction(q)[1].has(k)) and sp.Poly(q, k).degree() == 3
    check("(E3) Gosper step for %s: numerator/den = q_%s(k,a) + [g(k+1,a)T_{k+1}/T_k - g(k,a)], q_%s a cubic POLYNOMIAL in k"
          % (("P(k)" if name == 'P' else "186k-80"), name, name), good)
    cert[name] = sp.Poly(q, k)
    dens = sp.lcm([sp.denom(sp.cancel(cf)) for cf in cert[name].all_coeffs()])
    check("      a-denominators of q_%s divide Z(a), whose zeros are a = -8/3, -5/3, -4/3, -2/3, -1/3, 1/3, 2/3, 5/3 (none in |a| <= 1/4)" % name,
          sp.rem(sp.expand(Z), dens, a) == 0 and sorted(sp.solve(Z, a)) == sorted([R(-8, 3), R(-5, 3), R(-4, 3), R(-2, 3), R(-1, 3), R(1, 3), R(2, 3), R(5, 3)]))
qP, qL = cert['P'], cert['L']
sig = [z/(1-z)]
for j in range(1, 4):
    sig.append(sp.factor(z*sp.diff(sig[-1], z)))
check("(E4) sigma_j(z) = (z d/dz)^j [z/(1-z)] has Taylor coefficients k^j (k = 1..12, j = 0..3)",
      all(sp.series(sig[j], z, 0, 13).removeO().coeff(z, n) == n**j for j in range(4) for n in range(1, 13)))
Qof = lambda q: sum(cf*sig[j] for j, cf in enumerate(q.all_coeffs()[::-1]))
D = 8 + t*(1-t)**3
check("D = 8 + t(1-t)^3 = -(t+1) C(t);  1 - z(t) = D/8", sp.expand(D + (t+1)*C) == 0 and zero(1 - x*t*(1-t)**3 - D/8))
zt = x*t*(1-t)**3
U = sp.cancel(Qof(qP).subs(a, 0).subs(z, zt)/t)
V = sp.cancel(sp.diff(Qof(qP), a).subs(a, 0).subs(z, zt)/t)
W = sp.cancel(Qof(qL).subs(a, 0).subs(z, zt)/t)
T1 = x*6/((a+1)*(a+2)*(a+3)*(a+4))
check("T_1(a) = -(6/8)/((a+1)(a+2)(a+3)(a+4))", sp.simplify(sp.gammasimp(Tsym(1) - T1)) == 0)
cP = sp.diff((dP*quart/den).subs(k, 1)*T1, a).subs(a, 0)
cL = ((dL*quart/den).subs(k, 1)*T1).subs(a, 0)
check("cP = d/da G^P_1(a)|_0 = -11907/800,  cL = G^L_1(0) = -3159/160", cP == R(-11907, 800) and cL == R(-3159, 160))
Dp = sp.diff(D, t)
check("(E5) U = A' - 10/(t+1) - 7 C'/C", zero(U - (sp.diff(A, t) - 10/(t+1) - 7*sp.diff(C, t)/C)))
check("(E6) D'/D = 1/(t+1) + C'/C", zero(Dp/D - 1/(t+1) - sp.diff(C, t)/C))
check("(E7) -U - 7 D'/D = -A' + 3/(t+1)", zero(-U - 7*Dp/D + sp.diff(A, t) - 3/(t+1)))
A0 = A - A.subs(t, 0)
check("A(0) = -833/40; (A - A(0))/t has no pole at t = 0", A.subs(t, 0) == R(-833, 40) and sp.denom(sp.cancel(A0/t)).subs(t, 0) != 0)
check("(E8) (A - A(0))/t - V - W = A2' - 8 D'/D", zero(A0/t - V - W - (sp.diff(A2, t) - 8*Dp/D)))
check("(E9) A2(1) - A2(0) = 13851/400 = -(cP + cL);  D(0) = D(1) = 8",
      A2.subs(t, 1) - A2.subs(t, 0) == R(13851, 400) and cP + cL == -R(13851, 400) and D.subs(t, 0) == 8 and D.subs(t, 1) == 8)
check("C has no zero in [0,1] (Sturm)", sp.Poly(C, t).count_roots(0, 1) == 0)

# the recorded explicit forms in certificates_independent.txt agree with what was just re-derived
import os
rec = {}
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates_independent.txt")) as fh:
    for line in fh:
        if " = " in line and not line.startswith(("q_P,0(0)", "q_P,1(0)", "q_P,2(0)", "q_P,3(0)", "A(0)", "A2(1)", "cP")):
            key, val = line.split(" = ", 1)
            rec[key.split(" [")[0].strip()] = sp.sympify(val, locals={'a': a, 'k': k, 't': t, 'z': z})
good = zero(rec["Z(a)"] - Z) and zero(rec["d_P(k,a)"] - dP) and zero(rec["d_L(k,a)"] - dL)
good &= all(zero(rec["q_%s,%d(a)" % (nm, j)] - cf) for nm, q in (('P', qP), ('L', qL)) for j, cf in enumerate(q.all_coeffs()[::-1]))
good &= all(zero(rec["sigma_%d(z)" % j] - sig[j]) for j in range(4))
good &= zero(rec["U(t)"] - U) and zero(rec["V(t)"] - V) and zero(rec["W(t)"] - W) and zero(rec["A(t)"] - A) and zero(rec["A2(t)"] - A2)
check("certificates_independent.txt (Z, d_P, d_L, q_P, q_L, sigma_j, U, V, W, A, A2) agrees with the re-derived objects", good and len(rec) == 20)

print("== numerical confirmation of every intermediate equality (40 digits)")
mp.mp.dps = 50
tol = mp.mpf(10)**-40
f = lambda e: sp.lambdify(t, e, 'mpmath')
Tn = lambda kk, aa=0: mp.mpf(-1)**kk/mp.mpf(8)**kk*mp.beta(kk+aa, 3*kk+1)
dTn = lambda kk: Tn(kk)*(mp.psi(0, kk) - mp.psi(0, 4*kk+1))
Pn = lambda kk: 415*kk*kk - 343*kk + 62
dn = lambda kk: (3*kk-1)*(3*kk-2)
N = 130
S = mp.fsum((Pn(kk)*(mp.harmonic(4*kk-1)-mp.harmonic(kk-1)) - mp.mpf(581*kk*kk-229*kk-6)/(4*kk))
            / (kk*dn(kk)*mp.mpf(-8)**kk*mp.binomial(4*kk, kk)) for kk in range(1, N))
Fp = mp.fsum(Pn(kk)*dTn(kk)/dn(kk) for kk in range(1, N))
G0 = mp.fsum(mp.mpf(249*kk*kk-143*kk+14)/(kk*dn(kk))*Tn(kk) for kk in range(1, N))
def num(name, v): check(name, abs(v) < tol, "|difference| = " + mp.nstr(abs(v), 3))
num("(0)  S = -F'(0) - G", S + Fp + G0)
aa = mp.mpf('0.13')
for nm, numr, d, q in [('P', P, dP, qP), ('L', Lin, dL, qL)]:
    numf = sp.lambdify(k, numr); qf = sp.lambdify((k, a), q.as_expr(), 'mpmath'); gf = sp.lambdify((k, a), d*quart/den, 'mpmath')
    lhs = mp.fsum(numf(kk)/mp.mpf(dn(kk))*Tn(kk, aa) for kk in range(1, N))
    rhs = mp.fsum(qf(kk, aa)*Tn(kk, aa) for kk in range(1, N)) - gf(1, aa)*Tn(1, aa)
    num("(1%s) Gosper-summed identity (%s) at a = 0.13, true Gamma functions" % ('a' if nm == 'P' else 'b', nm), lhs - rhs)
Uf, Vf, Wf, A0f = f(U), f(V), f(W), f(sp.cancel(A0/t))
pts = [0, mp.mpf(1)/1000, mp.mpf(1)/10, mp.mpf(1)/2, 1]
IU = mp.quad(lambda s: mp.log(s)*Uf(s), pts); IV = mp.quad(Vf, pts); IW = mp.quad(Wf, pts)
num("(2a) F'(0) = int log t U + int V - cP", Fp - (IU + IV - mp.mpf(cP.p)/cP.q))
Ilog = mp.quad(lambda s: mp.log(1 + s*(1-s)**3/8)/s, pts)
SumTk = mp.fsum(Tn(kk)/kk for kk in range(1, N))
num("(2c) sum_k T_k(0)/k = - int log(D/8)/t", SumTk + Ilog)
num("(2b) G = 7 sum_k T_k(0)/k + int W - cL", G0 - (7*SumTk + IW - mp.mpf(cL.p)/cL.q))
Dpf, Df = f(Dp), f(D)
num("(3a) int log(D/8)/t = - int log t D'/D", Ilog + mp.quad(lambda s: mp.log(s)*Dpf(s)/Df(s), pts))
dAf = f(sp.diff(A, t))
num("(3c) int log t A' = - int (A-A(0))/t", mp.quad(lambda s: mp.log(s)*dAf(s), pts) + mp.quad(A0f, pts))
num("(3d) int [(A-A(0))/t - V - W] = 13851/400", mp.quad(lambda s: A0f(s) - Vf(s) - Wf(s), pts) - mp.mpf(13851)/400)
I3 = mp.quad(lambda s: mp.log(s)/(1+s), pts)
num("(4)  3 int log t/(1+t) = -pi^2/4", 3*I3 + mp.pi**2/4)
num("     S = -pi^2/4", S + mp.pi**2/4)

print("verify_independent.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
