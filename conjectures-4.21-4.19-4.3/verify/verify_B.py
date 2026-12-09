#!/usr/bin/env python3
"""
verify_B.py -- checks for Section 5 of the paper: Theorem B = Sun's Conjecture 4.19, eqs (4.21), (4.22)
(arXiv:2307.03086v10).
  * every exact identity of the proof (sympy; arithmetic in Q(sqrt(-3)));
  * the orbit of the five-term "pair map" and the linear algebra of the final assembly;
  * an interval-arithmetic certification that arg(eta_1) + arg(eta_2) = 2 pi/3 (principal arguments),
    together with the exact argument used in the paper;
  * every intermediate equality numerically (mpmath; default 30 digits, set DPS=42 for more).
NOTE: the base-9 series converge like (243/256)^k; they are summed until the terms are below 10^-(DPS+8).
Requires: sympy, mpmath.  Prints PASS/FAIL lines, exits nonzero on failure.
"""
import os
import sys
import sympy as sp
import mpmath as mp

ok = True
def check(name, cond, info=""):
    global ok
    cond = bool(cond); ok &= cond
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""), flush=True)
def zero(e): return sp.simplify(sp.expand(sp.numer(sp.together(sp.expand(e))))) == 0

R = sp.Rational; I = sp.I
k, m, s = sp.symbols('k m sigma', real=True)
X = sp.Symbol('X')
r3 = sp.sqrt(3); w = R(-1, 2) + r3*I/2
den = (3*k-1)*(3*k-2); P = 13*k**2 - 15*k + 2
p = R(-1, 2) - r3*I/6; q = w/3
Phi = m**2 + p*m + q; Phib = m**2 + sp.conjugate(p)*m + sp.conjugate(q)
mu = m**3*(1-m)
rho = [R(4)*(4*k-1)*(4*k-2)/(3*(3*k-1)*(3*k-2)), R(4)*(4*k-1)/(3*(3*k-1)), R(4, 3), sp.Integer(1)]
e = [1/(4*k-1) + 1/(4*k-2), 1/(4*k-1), sp.Integer(0), -1/(4*k)]

print("== exact identities")
check("(5.1): 1 - 9 mu = 9 Phi conj(Phi);  Im Phi = (1-m)/(2 sqrt3);  Phi(0) = omega/3, Phi(1) = 1/3",
      zero(9*Phi*Phib - (1-9*mu)) and zero(sp.im(sp.expand(Phi)) - (1-m)/(2*r3)) and zero(Phi.subs(m, 0) - w/3) and zero(Phi.subs(m, 1) - R(1, 3)))
alpha = sp.Poly(sp.expand(3*sp.diff(Phi, m)*Phib), m); al = [alpha.coeff_monomial(m**j) for j in range(4)]
check("alpha = 3 Phi' conj(Phi) = 6m^3 + (-9/2 + i sqrt3/2) m^2 - i sqrt3 m + i sqrt3/3",
      zero(alpha.as_expr() - (6*m**3 + (-R(9, 2) + I*r3/2)*m**2 - I*r3*m + I*r3/3)))
check("(5.3): sum_j alpha_j rho_j = -(2i/(3 sqrt3)) P(k)/den   =>  a_k = -(2i/(3 sqrt3)) P(k) s_k", zero(sum(al[j]*rho[j] for j in range(4)) + 2*I/(3*r3)*P/den))
Ek = sum(al[j]*e[j]*rho[j] for j in range(4))
check("(5.3): Im sum_j alpha_j e_j rho_j = (12-4k)/(3 sqrt3 den)   [Re = -3/(2k)]",
      zero(sp.im(sp.expand(sp.together(Ek))) - (12-4*k)/(3*r3*den)) and zero(sp.re(sp.expand(sp.together(Ek))) + R(3, 2)/k))
check("(4k-1)/den = (18 rho_0 - 24 rho_1)/16", zero((18*rho[0]-24*rho[1])/16 - (4*k-1)/den))
s2 = 1 + s**2; ms = 1/s2; Z = 3*s/s2**2
u = (s**2 - r3*I*s + w)/(r3*I); um = u.subs(s, -s)
check("m = 1/(1+sigma^2):  z = 9 mu = Z^2 with Z = 3 sigma/(1+sigma^2)^2", zero(Z**2 - 9*mu.subs(m, ms)))
check("(5.12): 1+Z = 3(1-u)u^-/(1+sigma^2)^2;  1-Z = 3(1-u^-)u/(1+sigma^2)^2;  conj(u) = 1-u^-;  Phi = -omega u u^-/(1+sigma^2)^2",
      zero(1+Z - 3*(1-u)*um/s2**2) and zero(1-Z - 3*(1-um)*u/s2**2) and zero(sp.conjugate(u) - (1-um)) and zero(Phi.subs(m, ms) + w*u*um/s2**2))
kap = -2*I/r3
check("(5.13): (1/Z) dlog Phi(m(sigma))/dsigma = u'/u - (u^-)'/u^- - 2i/sqrt3",
      zero(sp.diff(Phi.subs(m, ms), s)/Phi.subs(m, ms)/Z - (sp.diff(u, s)/u - sp.diff(um, s)/um + kap)))
check("(5.14): u(0) = 1/(1-omega);  sigma dZ/dsigma = -(3/2)(4m-3) dm/dsigma", zero(u.subs(s, 0) - 1/(1-w)) and zero(s*sp.diff(Z, s) + R(3, 2)*(4*ms-3)*sp.diff(ms, s)))
nu_ = sp.expand(s**2 - I*r3*s + w)
check("Lemma 5.1: u != 0 on R (Im numerator = 0 only at sigma = 1/2, where Re numerator = -1/4)",
      sp.solve(sp.im(nu_), s) == [R(1, 2)] and sp.re(nu_).subs(s, R(1, 2)) == -R(1, 4))
b0 = (5 - r3*I)/2
check("(5.18): eta = m/(m-1) for the roots m of Phi are the roots of X^2 + ((5 - i sqrt3)/2) X + omega",
      zero((X-1)**2*Phi.subs(m, X/(X-1)) - (X**2 + b0*X + w)/3))
check("exact argument for (5.19): Im(eta_1 + eta_2) = Im(-b_0) = sqrt3/2 > 0", zero(sp.im(-b0) - r3/2))
def step(b, Pi): return (sp.simplify(-(2+b)/(1-Pi)), sp.simplify((1+b+Pi)/(1-Pi)**2))
x1, x2 = sp.symbols('x1 x2')
bb, PP = -(x1+x2), x1*x2
check("(5.21): if x_i are the roots of X^2+bX+Pi then (1-x_i)/(1-Pi) are the roots of X^2+b'X+Pi'",
      zero((1-x1)/(1-PP) + (1-x2)/(1-PP) + (-(2+bb)/(1-PP))) and zero((1-x1)*(1-x2)/(1-PP)**2 - (1+bb+PP)/(1-PP)**2))
orbit = [(b0, w)]
for _ in range(4): orbit.append(step(*orbit[-1]))
target = [(b0, w), (R(-5, 2) - I*r3/2, -w**2), (w, -w), (R(-3, 2) + I*r3/2, w**2), (p, q)]
check("(5.22): orbit ((5-i sqrt3)/2, w) -> ((-5-i sqrt3)/2, -w^2) -> (w, -w) -> ((-3+i sqrt3)/2, w^2) -> (p, q);  Pi != 1 at each step",
      all(zero(a[0]-b[0]) and zero(a[1]-b[1]) for a, b in zip(orbit, target)) and all(sp.simplify(o[1]-1) != 0 for o in orbit[:4]))
X0, X1, c1, c2, lam, J, K, T0, T1 = sp.symbols('X0 X1 c1 c2 lam J K T0 T1')
logPhi = X1 + lam/3 + c2/2
ImLam0 = R(4, 3)*lam - 2*logPhi
ImY1 = -2*c2 - logPhi + 2*X0 + 2/r3*J
dil = {X0: (R(4, 3)*lam - R(4, 3)*c1 - X1)/3, c2: R(2, 3)*c1}
L21 = sp.expand((-(3*r3/2)*(9*ImY1 - R(15, 2)*ImLam0) + 12*R(9, 4)*J).subs(dil))
check("assembly: 9 * LHS(4.21) = 27 sqrt3 Cl2(pi/3) = (243/4) K   =>  (4.21) = 27K/4",
      sp.expand(L21 - 27*r3*c1) == 0 and sp.expand(L21.subs(c1, 3*r3/4*K)/9 - R(27, 4)*K) == 0)
# T0 = sum s_k, T1 = sum k s_k;  J = (4/9)(4 T1 - T0);  -(3 sqrt3/2)*8*Im E_k = -4(12-4k) s_k
L22 = -(3*r3/2)*(-24*X1 - 27*ImY1 + R(21, 2)*ImLam0) - 4*(12*T0 - 4*T1) + (-160*T1 + 84*T0)
L22 = sp.expand(L22.subs(J, R(4, 9)*(4*T1-T0)).subs(dil))
check("assembly: 9 * LHS(4.22) = 12 sqrt3 pi log 3 - (837/4) K   =>  (4.22) = 4 pi log3/sqrt3 - 93K/4",
      sp.simplify(L22.subs(c1, 3*r3/4*K)/9 - (4*lam/r3 - R(93, 4)*K)) == 0)

print("== interval-arithmetic certification of arg eta_1 + arg eta_2 = 2 pi/3")
from mpmath import iv
iv.dps = 25
ir3 = iv.sqrt(3)
pr, pim = iv.mpf(-1)/2, -ir3/6
qr, qim = iv.mpf(-1)/6, ir3/6
dr = pr*pr - pim*pim - 4*qr; di = 2*pr*pim - 4*qim               # discriminant p^2 - 4q
mod = iv.sqrt(dr*dr + di*di)
sa = iv.sqrt((mod+dr)/2); sb = iv.sqrt((mod-dr)/2)
cert = di.b < 0                                                    # Im disc < 0  =>  sqrt(disc) = sa - i sb
sr_, si_ = sa, -sb
tot = iv.mpf(0); info = []
for sg in (1, -1):
    mr = (-pr + sg*sr_)/2; mi = (-pim + sg*si_)/2
    nr, ni = mr - 1, mi
    dd = nr*nr + ni*ni
    er = (mr*nr + mi*ni)/dd; ei = (mi*nr - mr*ni)/dd               # eta = m/(m-1)
    cert &= not (er.a <= 0 <= er.b) and not (ei.a <= 0 <= ei.b)    # eta off both axes (in particular not real)
    ar = iv.atan2(ei, er); tot += ar
    info.append("arg eta in [%s, %s]" % (mp.nstr(mp.mpf(ar.a), 17), mp.nstr(mp.mpf(ar.b), 17)))
check("interval arithmetic: both eta_i are off the real axis and the sum of principal arguments is > 0, hence = 2 pi/3 (not -4 pi/3)",
      cert and tot.a > 0 and (2*iv.pi/3).a <= tot.b and tot.a <= (2*iv.pi/3).b, "; ".join(info) + "; sum in [%s, %s]" % (mp.nstr(mp.mpf(tot.a), 17), mp.nstr(mp.mpf(tot.b), 17)))

print("== numerics")
DPS = int(os.environ.get("DPS", "30")); mp.mp.dps = DPS
TOL = mp.mpf(10)**-(DPS-7)
def small(x): return abs(x) < TOL
wn = mp.expj(2*mp.pi/3); pn = -mp.mpf(1)/2 - 1j*mp.sqrt(3)/6; qn = wn/3
Ph = lambda mm: mm*mm + pn*mm + qn; dl = lambda mm: (2*mm + pn)/Ph(mm)
zf = lambda mm: 9*mm**3*(1-mm)
Li = lambda z: mp.polylog(2, z)
D = lambda z: mp.im(Li(z)) + mp.arg(1-z)*mp.log(abs(z))
Cl = lambda th: mp.clsin(2, th)
Kc = (mp.zeta(2, mp.mpf(1)/3) - mp.zeta(2, mp.mpf(2)/3))/9
c1n, c2n = Cl(mp.pi/3), Cl(2*mp.pi/3)
check("[num] Cl2(2pi/3) = (sqrt3/2) K;  Cl2(pi/3) = (3/2) Cl2(2pi/3) = (3 sqrt3/4) K", small(c2n - mp.sqrt(3)/2*Kc) and small(c1n - 1.5*c2n))
xc, yc = mp.mpc('0.3', '0.8'), mp.mpc('-1.2', '0.45')
check("[num] five-term relation for D at a random complex pair; D(e^{it}) = Cl2(t)",
      small(D(xc) + D(yc) + D((1-xc)/(1-xc*yc)) + D(1-xc*yc) + D((1-yc)/(1-xc*yc))) and small(D(mp.expj(1)) - Cl(1)))
pts = mp.linspace(0, 1, 9)
A = lambda zz: mp.atanh(mp.sqrt(zz))/mp.sqrt(zz) if zz > 0 else mp.mpf(1)
br = lambda f: mp.im(mp.quad(lambda mm: f(mm)*dl(mm), pts))
Y1 = mp.quad(lambda mm: A(zf(mm))*dl(mm), pts); Lam0 = -mp.quad(lambda mm: mp.log(1-zf(mm))*dl(mm), pts)
X0n = br(mp.log); X1n = br(lambda mm: mp.log(1-mm)); lamn = mp.pi*mp.log(3)
ILP = br(lambda mm: mp.log(abs(Ph(mm))))
Jn = mp.quad(lambda ss: mp.atanh(3*ss/(1+ss*ss)**2), [0, mp.mpf(1)/2, 1, 3, 20, mp.inf])
check("[num] a_k = 3(b_{k-1} - b_k) = -(2i/(3 sqrt3)) P(k) s_k, k = 1..3",
      all(small(3*mp.quad(lambda mm: zf(mm)**(n-1)*(1-zf(mm))*dl(mm), pts) + 2j/(3*mp.sqrt(3))*(13*n*n-15*n+2)*mp.mpf(9)**n*mp.beta(n, 3*n+1)/((3*n-1)*(3*n-2))) for n in (1, 2, 3)))
check("[num] theta(0) = 2pi/3, theta(1) = 0;  Im Phi > 0 on [0,1)", small(mp.arg(Ph(0)) - 2*mp.pi/3) and small(mp.arg(Ph(1))) and all(mp.im(Ph(mm)) > 0 for mm in mp.linspace(0, 0.999, 50)))
check("[num] (5.10): <log|Phi|> = <log(1-m)> + (pi/3) log 3 + Cl2(2pi/3)/2", small(ILP - (X1n + lamn/3 + c2n/2)))
check("[num] (5.11): Im Lambda_0 = (2/3) pi log 3 - 2<log(1-m)> - Cl2(2pi/3)", small(mp.im(Lam0) - (2*lamn/3 - 2*X1n - c2n)))
check("[num] (5.16): Im Y_1 = -2 Cl2(2pi/3) - <log|Phi|> + 2<log m> + (2/sqrt3) J", small(mp.im(Y1) - (-2*c2n - ILP + 2*X0n + 2/mp.sqrt(3)*Jn)))
check("[num] J = (3/2) int_0^1 (3-4m)/(1-z) dm", small(Jn - 1.5*mp.quad(lambda mm: (3-4*mm)/(1-zf(mm)), pts)))
rts = mp.polyroots([1, pn, qn], maxsteps=200, extraprec=200)
eta = [r/(r-1) for r in rts]
check("[num] eta_1 eta_2 = omega;  arg eta_1 + arg eta_2 = 2pi/3", small(eta[0]*eta[1] - wn) and small(mp.arg(eta[0]) + mp.arg(eta[1]) - 2*mp.pi/3))
for i in (0, 1):
    check("[num] (D1) at the root m_%d: int log m/(m-m_i) = Li2(1/m_i), int log(1-m)/(m-m_i) = -Li2(1/(1-m_i))" % (i+1),
          small(mp.quad(lambda mm: mp.log(mm)/(mm-rts[i]), pts) - Li(1/rts[i])) and small(mp.quad(lambda mm: mp.log(1-mm)/(mm-rts[i]), pts) + Li(1/(1-rts[i]))))
    check("[num] Im[3 Li2(1/m_%d) - Li2(1/(1-m_%d))] = -4 D(m_i) + log 9 * arg eta_i;  D(eta_i) = -D(m_i)" % (i+1, i+1),
          small(mp.im(3*Li(1/rts[i]) - Li(1/(1-rts[i]))) - (-4*D(rts[i]) + mp.log(9)*mp.arg(eta[i]))) and small(D(eta[i]) + D(rts[i])))
S0 = D(eta[0]) + D(eta[1])
check("[num] (5.20): 3<log m> + <log(1-m)> = 4 S_0 + (4/3) pi log 3;  S_0 = -Cl2(pi/3)/3  => Lemma 5.2", small(3*X0n + X1n - (4*S0 + 4*lamn/3)) and small(S0 + c1n/3))
xs = eta[:]; Pl = [wn, -wn**2, -wn, wn**2]; chain_ok = True
for n in range(4):
    Pn_ = xs[0]*xs[1]; new = [(1-xx)/(1-Pn_) for xx in xs]
    chain_ok &= small(Pn_ - Pl[n]) and small(D(xs[0]) + D(xs[1]) + D(new[0]) + D(1-Pn_) + D(new[1]))
    xs = new
chain_ok &= small(min(abs(xs[0]-rts[0]) + abs(xs[1]-rts[1]), abs(xs[0]-rts[1]) + abs(xs[1]-rts[0])))
check("[num] five-term ladder: products omega, -omega^2, -omega, omega^2; each five-term instance; fourth iterate of {eta_i} = {m_i}", chain_ok)
check("[num] D(1-w) = -c_2, D(-w) = -c_1, D(-w^2) = c_1, D(1-w^2) = c_2, D(1/(1-w)) = c_2",
      small(D(1-wn) + c2n) and small(D(-wn) + c1n) and small(D(-wn**2) - c1n) and small(D(1-wn**2) - c2n) and small(D(1/(1-wn)) - c2n))
# base-9 series (slow): incremental weights and harmonic numbers
sums = dict(one=mp.mpf(0), k1=mp.mpf(0), Ha=mp.mpf(0), Hb=mp.mpf(0), Hc=mp.mpf(0), ImE=mp.mpf(0), r21=mp.mpf(0), r22=mp.mpf(0))
sk = mp.mpf(9)/8; H1 = mp.mpf(0); H2 = mp.mpf(1); H4 = mp.mpf(11)/6; n = 1
while True:
    Pk = 13*n*n - 15*n + 2
    sums['one'] += Pk*sk; sums['k1'] += (4*n-1)*sk; sums['Ha'] += Pk*H1*sk; sums['Hb'] += Pk*H2*sk; sums['Hc'] += Pk*H4*sk
    sums['ImE'] += (12-4*n)/(3*mp.sqrt(3))*sk
    sums['r21'] += (Pk*(3*H2-4*H1) + 12*(4*n-1))*sk/9; sums['r22'] += (Pk*(8*H4-9*H2) - 160*n + 84)*sk/9
    if sk*n*n*mp.log(4*n+3) < mp.mpf(10)**-(DPS+8): break
    sk *= mp.mpf(9)*n*(3*n-1)*(3*n-2)*(3*n+3)/((4*n+4)*(4*n+3)*(4*n+2)*(4*n+1))
    H1 += mp.mpf(1)/n; H2 += mp.mpf(1)/(2*n) + mp.mpf(1)/(2*n+1); H4 += sum(mp.mpf(1)/(4*n+i) for i in range(4)); n += 1
print("      (base-9 series summed to k = %d)" % n)
c32 = 3*mp.sqrt(3)/2
check("[num] (4.21) = 27K/4;  (4.22) = 4 pi log3/sqrt3 - 93K/4;  (4.20): sum 9^(k-1) P(k)/(k(3k-1)(3k-2)C(4k,k)) = pi/sqrt3",
      small(sums['r21'] - 27*Kc/4) and small(sums['r22'] - (4*mp.pi*mp.log(3)/mp.sqrt(3) - 93*Kc/4)) and small(sums['one']/9 - mp.pi/mp.sqrt(3)))
check("[num] (5.6): sum P H_{k-1} s_k = -(9 sqrt3/2) Im Lambda_0", small(sums['Ha'] + c32*3*mp.im(Lam0)))
check("[num] (5.7): sum P (H_{2k-1}-H_{k-1}) s_k = -(9 sqrt3/2) Im(Y_1 - Lambda_0/2)", small(sums['Hb'] - sums['Ha'] + c32*3*mp.im(Y1 - Lam0/2)))
check("[num] (5.8): sum P (H_{4k-1}-H_{k-1}) s_k = -(3 sqrt3/2)(-3<log(1-m)> + sum Im E_k)", small(sums['Hc'] - sums['Ha'] + c32*(-3*X1n + sums['ImE'])))
check("[num] (5.17): sum (4k-1) s_k = (9/4) J", small(sums['k1'] - 2.25*Jn))
check("[num] the real parts of Y_1 and Lambda_0 vanish (a_k is purely imaginary)", small(mp.re(Y1)) and small(mp.re(Lam0)))

print("verify_B.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
