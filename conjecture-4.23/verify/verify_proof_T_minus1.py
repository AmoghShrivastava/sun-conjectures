#!/usr/bin/env python3
"""
Exact verification of every algebraic identity used in the proof of Theorem 1
(Sun's Conjecture 4.23), i.e. Section 3 of paper/sun423.tex, plus numerical
confirmation (40 digits) of every analytic step.

Notation as in the paper:  x = -1/8,  B_k(a) = B(k+a, 3k+1),
    u(t) = x t (1-t)^3,  D = 1-u,  Delta(t) = -8 - t(1-t)^3 = (t+1)(t^3-4t^2+7t-8).

Requires: sympy, mpmath.
"""
import sys
from fractions import Fraction as Fr
from math import comb
import sympy as sp
import mpmath as mp

R = sp.Rational
k, a, t = sp.symbols('k a t')
ok = True
def check(name, cond, info=""):
    global ok
    ok &= bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""))
def zero(e):
    return sp.cancel(sp.together(e)) == 0

# ------------------------------------------------------------------ data of the proof
x = R(-1, 8)
P = 415*k**2 - 343*k + 62
Q = -(581*k**2 - 229*k - 6)/(4*k)
den = 3*k*(3*k-1)*(3*k-2)
s = (468*k - 72)/5 + a*(4374*k - 1836)/25
p0 = R(5395, 6)*k**2 - R(17111, 30)*k + R(1484, 15)
p1 = R(6723, 4)*k**2 - R(184171, 300)*k + R(7949, 150)
c = R(371, 15)
s2 = (144 - 972*k)/5
p2 = -R(3735, 2)*k**2 + R(35219, 30)*k - R(1088, 15)
dG1 = R(-1269, 100)
G2_1 = R(207, 10)
Delta = (t+1)*(t**3 - 4*t**2 + 7*t - 8)
NV = 252*t**7 - 1371*t**6 + 3018*t**5 - 14410*t**4 + 38028*t**3 - 42411*t**2 + 19270*t + 32440
N3 = 9852*t**7 - 54741*t**6 + 124278*t**5 - 563510*t**4 + 1462668*t**3 - 1621221*t**2 + 722810*t + 1152760
V = 4*NV/(15*Delta**2)
V3 = 2*N3/(75*Delta**2)
kappa = R(4888, 75)

print("== Step 0: Beta-function facts")
B = lambda kk, aa: sp.gamma(kk+aa)*sp.gamma(3*kk+1)/sp.gamma(4*kk+aa+1)
ratio = (k+a)*(3*k+1)*(3*k+2)*(3*k+3)/((4*k+a+1)*(4*k+a+2)*(4*k+a+3)*(4*k+a+4))
check("B_{k+1}(a)/B_k(a) = (k+a)(3k+1)(3k+2)(3k+3)/((4k+a+1)...(4k+a+4))",
      sp.simplify(sp.gammasimp(B(k+1, a)/B(k, a)) - ratio) == 0)
tau = sp.gamma(k+a)*sp.gamma(3*k-2)/sp.gamma(4*k+a)
check("tau_k(a) = (4k+a) B_k(a) / (3k(3k-1)(3k-2))", sp.simplify(sp.gammasimp(tau/B(k, a)) - (4*k+a)/den) == 0)
check("B_k(0) = 1/(k binom(4k,k)) for k = 1..40",
      all(Fr(sp.factorial(n-1)*sp.factorial(3*n), sp.factorial(4*n)) == Fr(1, n*comb(4*n, n)) for n in range(1, 41)))
check("B_1(a) = 6/((a+1)(a+2)(a+3)(a+4))", sp.simplify(sp.gammasimp(B(1, a)) - 6/((a+1)*(a+2)*(a+3)*(a+4))) == 0)
check("Sun's summand: P = 415k^2-343k+62 and Q = -(581k^2-229k-6)/(4k) are P_T, Q_T at T=-1",
      zero(P - (-(4*(-1)-1)*(16+40+27)*k**2 + (-48-140-128-27)*k - 2*(-4-12-12-3)))
      and zero(Q - (((-8+1)*(16+40+27)*k - (-48-128-80+27))/4 + R(3, 2)/k)))

print("== Step 1: telescoping certificates")
g = (4*k+a-3)*(4*k+a-2)*(4*k+a-1)*(4*k+a)*s/den
check("g(k+1,a) B_{k+1}(a)/B_k(a) = (k+a) s(k+1,a)", zero(g.subs(k, k+1)*ratio - (k+a)*s.subs(k, k+1)))
p = P*(4*k+a)/den - x*(k+a)*s.subs(k, k+1) + g
check("p(k,0) = p0(k)   (polynomial in k)", zero(p.subs(a, 0) - p0))
check("d/da p(k,a)|_{a=0} = p1(k) + c/k", zero(sp.diff(p, a).subs(a, 0) - p1 - c/k))
G1 = sp.cancel(g.subs(k, 1)*x*6/((a+1)*(a+2)*(a+3)*(a+4)))
check("G(1,a) = -9(141a+110)/100", zero(G1 + R(9, 100)*(141*a+110)))
check("dG1 := + d/da G(1,a)|_{a=0} = -1269/100", sp.diff(G1, a).subs(a, 0) == dG1)
g2 = 4*(4*k-1)*(4*k-2)*(4*k-3)*s2/(3*(3*k-1)*(3*k-2))
check("g2(k+1) B_{k+1}(0)/B_k(0) = k s2(k+1)", zero(g2.subs(k, k+1)*ratio.subs(a, 0) - k*s2.subs(k, k+1)))
check("4Q(k)/(3(3k-1)(3k-2)) = p2(k) + 1/k + x k s2(k+1) - g2(k)",
      zero(4*Q/(3*(3*k-1)*(3*k-2)) - (p2 + 1/k + x*k*s2.subs(k, k+1) - g2)))
check("G2(1) = g2(1) x B_1(0) = 207/10", g2.subs(k, 1)*x*R(1, 4) == G2_1)
check("dG1 - G2(1) = -3339/100,  1 - c = -356/15", dG1 - G2_1 == R(-3339, 100) and 1 - c == R(-356, 15))
check("p2 - p1 = -14193k^2/4 + 178787k/100 - 18829/150",
      sp.expand(p2 - p1 - (-R(14193, 4)*k**2 + R(178787, 100)*k - R(18829, 150))) == 0)

# exact check of the telescoped partial sums, with honest harmonic numbers, in rational arithmetic
def H(n): return sum(Fr(1, j) for j in range(1, n+1))
Bk = lambda n: Fr(1, n*comb(4*n, n))
h = lambda n: H(4*n) - H(n-1)
xF = Fr(-1, 8)
fr = lambda e: Fr(int(sp.numer(e)), int(sp.denom(e)))
g_0 = sp.cancel(g.subs(a, 0)); g_a = sp.cancel(sp.diff(g, a).subs(a, 0))
g_at = lambda n: g_0.subs(k, n); ga_at = lambda n: g_a.subs(k, n)
def dG(n):      # d/da [ g(n,a) x^n B_n(a) ] at a=0
    return xF**n*Bk(n)*(fr(ga_at(sp.Integer(n))) - fr(g_at(sp.Integer(n)))*h(n))
g2_at = lambda n: g2.subs(k, n)
G2 = lambda n: fr(g2_at(sp.Integer(n)))*xF**n*Bk(n)
pol = lambda q, n: fr(q.subs(k, n))
lhs = Fr(0); rhs = Fr(0); good = True
for N in range(1, 31):
    lhs += (pol(P, N)*(H(4*N-1)-H(N-1)) + pol(Q, N))*xF**N/(N*(3*N-1)*(3*N-2)*comb(4*N, N))
    rhs += (pol(p0, N)*h(N) + pol(p2, N) - pol(p1, N) + (1-fr(c))/N)*xF**N*Bk(N)
    good &= (lhs == Fr(3, 4)*(rhs + dG(1) - dG(N+1) - G2(1) + G2(N+1)))
check("telescoped partial-sum identity holds EXACTLY (rational arithmetic) for N = 1..30", good)
check("dG(1) = dG1 and G2(1) recomputed in rational arithmetic", dG(1) == Fr(-1269, 100) and G2(1) == Fr(207, 10))

print("== Step 2: generating functions")
U = sp.symbols('U')
sig = [U/(1-U), U/(1-U)**2, U*(1+U)/(1-U)**3]
check("sigma_j(u) = sum_k k^j u^k: sigma_{j+1} = u d/du sigma_j and sigma_0 = u/(1-u)",
      zero(sig[1] - U*sp.diff(sig[0], U)) and zero(sig[2] - U*sp.diff(sig[1], U)))
check("sigma_j Taylor coefficients equal k^j for k = 1..12",
      all(sp.series(sig[j], U, 0, 13).removeO().coeff(U, n) == n**j for j in range(3) for n in range(1, 13)))
u = x*t*(1-t)**3
D = 1 - u
def W(q):
    co = sp.Poly(q, k).all_coeffs()[::-1]
    return sum(cj*sj.subs(U, u) for cj, sj in zip(co, sig))/t
check("Delta(t) = -8 - t(1-t)^3 = -8 D(t)", sp.expand(Delta - (-8 - t*(1-t)**3)) == 0 and zero(Delta + 8*D))
check("Delta has no zero on [0,1] (Sturm), Delta(0) = Delta(1) = -8",
      sp.Poly(sp.expand(Delta), t).count_roots(0, 1) == 0 and Delta.subs(t, 0) == -8 and Delta.subs(t, 1) == -8)
L = -W(p0) + (1-c)*sp.diff(D, t)/D
M = W(p2 - p1)

print("== Step 3: Hermite-reduction certificates")
check("L = V' + 4/(t+1)", zero(L - sp.diff(V, t) - 4/(t+1)))
V0 = V.subs(t, 0)
check("V(0) = 811/6", V0 == R(811, 6))
check("(V - V(0))/t has no pole at t = 0", sp.denom(sp.cancel((V-V0)/t)).subs(t, 0) != 0)
check("M - (V-V(0))/t = V3' + (4888/75) Delta'/Delta",
      zero(M - (V-V0)/t - sp.diff(V3, t) - kappa*sp.diff(Delta, t)/Delta))
check("V3(0) = 28819/60, V3(1) = 38528/75, V3(1) - V3(0) = 3339/100",
      V3.subs(t, 0) == R(28819, 60) and V3.subs(t, 1) == R(38528, 75) and V3.subs(t, 1)-V3.subs(t, 0) == R(3339, 100))
check("rational remainder V3(1) - V3(0) + dG1 - G2(1) = 0", V3.subs(t, 1) - V3.subs(t, 0) + dG1 - G2_1 == 0)

print("== Numerical confirmation of each analytic step (40 digits)")
mp.mp.dps = 50
tol = mp.mpf(10)**-40
K = 70
xm = mp.mpf(-1)/8
Hm = mp.harmonic
Bm = lambda n, aa=0: mp.beta(n+aa, 3*n+1)
taum = lambda n, aa=0: mp.gamma(n+aa)*mp.gamma(3*n-2)/mp.gamma(4*n+aa)
f = lambda e, v=k: sp.lambdify(v, e, 'mpmath')
Pm, Qm, p0m, p1m, p2m = f(P), f(Q), f(p0), f(p1), f(p2)
cm = mp.mpf(371)/15
hm = lambda n: Hm(4*n) - Hm(n-1)
rng = range(1, K+1)
S = mp.fsum((Pm(n)*(Hm(4*n-1)-Hm(n-1)) + Qm(n))/(n*(3*n-1)*(3*n-2)*mp.mpf(-8)**n*mp.binomial(4*n, n)) for n in rng)
def num(name, v): check(name, abs(v) < tol, "|difference| = " + mp.nstr(abs(v), 3))
num("d/da B_k(a)|_0 = -(H_{4k}-H_{k-1}) B_k(0), k=1,2,5",
    max(abs(Bm(n)*(mp.psi(0, n)-mp.psi(0, 4*n+1)) + hm(n)*Bm(n)) for n in (1, 2, 5)))
num("int_0^1 t^{k-1}(1-t)^{3k} log t dt = -(H_{4k}-H_{k-1}) B_k(0), k=1,2,5",
    max(abs(mp.quad(lambda z: z**(n-1)*(1-z)**(3*n)*mp.log(z), [0, 0.01, 0.5, 1]) + hm(n)*Bm(n)) for n in (1, 2, 5)))
Phi1 = mp.fsum(Pm(n)*xm**n*taum(n)*(mp.psi(0, n)-mp.psi(0, 4*n)) for n in rng)       # Phi'(0), termwise
Psi = mp.fsum(Qm(n)*xm**n*taum(n) for n in rng)
num("S = (3/4)( -Phi'(0) + Psi )", S - mp.mpf(3)/4*(-Phi1 + Psi))
aa = mp.mpf('0.2')
g_m = sp.lambdify((k, a), g, 'mpmath'); p_m = sp.lambdify((k, a), p, 'mpmath')
num("Phi(a) = sum p(k,a) x^k B_k(a) - G(1,a) at a = 0.2 (true Gamma functions)",
    mp.fsum(Pm(n)*xm**n*taum(n, aa) for n in rng) - (mp.fsum(p_m(n, aa)*xm**n*Bm(n, aa) for n in rng) - g_m(1, aa)*xm*Bm(1, aa)))
Sp0h = mp.fsum(p0m(n)*hm(n)*xm**n*Bm(n) for n in rng)
Sp21 = mp.fsum((p2m(n)-p1m(n))*xm**n*Bm(n) for n in rng)
Sinv = mp.fsum(xm**n*Bm(n)/n for n in rng)
brace = Sp0h + Sp21 + (1-cm)*Sinv + mp.mpf(-1269)/100 - mp.mpf(207)/10
num("S = (3/4){ sum[p0 h + p2 - p1 + (1-c)/k] x^k B_k + dG1 - G2(1) }", S - mp.mpf(3)/4*brace)
Wp0, Wp21, Df, dDf, Lf, Mf, Vf, V3f = f(W(p0), t), f(W(p2-p1), t), f(D, t), f(sp.diff(D, t), t), f(L, t), f(M, t), f(V, t), f(V3, t)
pts = [0, mp.mpf(1)/1000, mp.mpf(1)/10, mp.mpf(1)/2, 1]
num("sum p0(k) h_k x^k B_k = - int_0^1 W_{p0}(t) log t dt", Sp0h + mp.quad(lambda z: Wp0(z)*mp.log(z), pts))
num("sum (p2-p1)(k) x^k B_k = int_0^1 W_{p2-p1}(t) dt", Sp21 - mp.quad(Wp21, pts))
num("sum x^k B_k/k = - int_0^1 log D(t)/t dt", Sinv + mp.quad(lambda z: mp.log(Df(z))/z, pts))
num("- int_0^1 log D/t dt = int_0^1 log t D'/D dt", mp.quad(lambda z: mp.log(Df(z))/z, pts) + mp.quad(lambda z: mp.log(z)*dDf(z)/Df(z), pts))
I4 = mp.quad(lambda z: mp.log(z)/(1+z), pts)
Vq = f(sp.cancel((V-V0)/t), t)                     # (V-V(0))/t as a cancelled rational function, regular at 0
IV = mp.quad(Vq, pts)
num("int_0^1 L log t dt = - int_0^1 (V-V(0))/t dt + 4 int_0^1 log t/(1+t) dt",
    mp.quad(lambda z: Lf(z)*mp.log(z), pts) - (-IV + 4*I4))
num("int_0^1 [M - (V-V(0))/t] dt = V3(1) - V3(0) = 3339/100", mp.quad(Mf, pts) - IV - mp.mpf(3339)/100)
IL = mp.quad(lambda z: Lf(z)*mp.log(z), pts); IM = mp.quad(Mf, pts)
num("{...} = int_0^1 (L log t + M) dt + dG1 - G2(1)", brace - (IL + IM - mp.mpf(3339)/100))
num("int_0^1 (L log t + M) dt - 3339/100 = 4 int_0^1 log t/(1+t) dt", IL + IM - mp.mpf(3339)/100 - 4*I4)
num("int_0^1 log t/(1+t) dt = -pi^2/12", I4 + mp.pi**2/12)
num("S = -pi^2/4", S + mp.pi**2/4)

print("verify_proof_T_minus1.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
