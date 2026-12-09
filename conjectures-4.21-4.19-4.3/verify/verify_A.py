#!/usr/bin/env python3
"""
verify_A.py -- checks for Sections 2-4 of the paper:
  * Lemma 2.1 (Beta ratios, log-weighted Beta integrals);
  * the family  sum_k [P_T(k)(H_{4k-1}-H_{k-1}) + Q_T(k)] / (k(3k-1)(3k-2)C(4k,k)(T(1-T)^3)^k) = 3 Li_2(1/T)
    (certificate identities with T and k symbolic; numerics at real and complex T);
  * Theorem A = Sun's Conjecture 4.21, eqs (4.23), (4.24) (arXiv:2307.03086v10): every exact identity
    of the proof (sympy) and every intermediate equality numerically (mpmath, 40 digits).
Requires: sympy, mpmath.  Prints PASS/FAIL lines, exits nonzero on failure.
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial
import sympy as sp
import mpmath as mp

ok = True
def check(name, cond, info=""):
    global ok
    cond = bool(cond); ok &= cond
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""), flush=True)
def zero(e): return sp.simplify(sp.expand(sp.numer(sp.together(sp.expand(e))))) == 0

R = sp.Rational; I = sp.I
k, m, t, T, y = sp.symbols('k m t T y')
den = (3*k-1)*(3*k-2)
mu = m**3*(1-m)
rho = [R(4)*(4*k-1)*(4*k-2)/(3*(3*k-1)*(3*k-2)), R(4)*(4*k-1)/(3*(3*k-1)), R(4, 3), sp.Integer(1)]
e = [1/(4*k-1) + 1/(4*k-2), 1/(4*k-1), sp.Integer(0), -1/(4*k)]

print("== Lemma 2.1")
Bex = lambda p, q: Fr(factorial(p-1)*factorial(q-1), factorial(p+q-1))
Bs = lambda p, q: sp.gamma(p)*sp.gamma(q)/sp.gamma(p+q)
check("B_k = B(k,3k+1) = 1/(k C(4k,k)) and B(3k-2+j,k) = rho_j(k) B_k, exactly for k = 1..30",
      all(Bex(n, 3*n+1) == Fr(1, n*comb(4*n, n)) and
          all(Bex(3*n-2+j, n) == Fr(int(rho[j].subs(k, n).p), int(rho[j].subs(k, n).q))*Bex(n, 3*n+1) for j in range(4)) for n in range(1, 31)))
check("B(3k-2+j,k)/B_k = rho_j(k) symbolically (Gamma functions)",
      all(sp.simplify(sp.gammasimp(Bs(3*k-2+j, k)/Bs(k, 3*k+1)) - rho[j]) == 0 for j in range(4)))
check("H_{4k-3+j} = H_{4k-1} - e_j(k), k = 1..10", all(sp.harmonic(4*n-3+j) == sp.harmonic(4*n-1) - e[j].subs(k, n) for n in range(1, 11) for j in range(4)))
mp.mp.dps = 40
TOL = mp.mpf(10)**-33
def small(x): return abs(x) < TOL
for (p, q) in ((4, 2), (7, 3)):
    check("[num] int_0^1 m^(p-1)(1-m)^(q-1) log(1-m) dm = B(p,q)(psi(q) - psi(p+q)) at (p,q) = (%d,%d)" % (p, q),
          small(mp.quad(lambda z: z**(p-1)*(1-z)**(q-1)*mp.log(1-z), [0, 0.5, 1]) - mp.beta(p, q)*(mp.digamma(q) - mp.digamma(p+q))))

print("== Section 3: the family (T, k symbolic)")
c = T*(1-T)**3
aT = sp.cancel(3*(c-mu)/(m-(1-T)))
check("alpha_T = 3(c - mu)/(m - (1-T)) is the polynomial 3(m^3 - T m^2 + (T^2-T) m - T(T-1)^2)",
      sp.expand(aT - 3*(m**3 - T*m**2 + (T**2-T)*m - T*(T-1)**2)) == 0)
aTj = [sp.Poly(aT, m).coeff_monomial(m**j) for j in range(4)]
PT = -(4*T-1)*(16*T**2-40*T+27)*k**2 + (48*T**3-140*T**2+128*T-27)*k - 2*(4*T**3-12*T**2+12*T-3)
QT = ((8*T+1)*(16*T**2-40*T+27)*k - (48*T**3-128*T**2+80*T+27))/4 + R(3, 2)/k
check("sum_j alpha_{T,j} rho_j(k) = P_T(k)/((3k-1)(3k-2))", zero(sum(aTj[j]*rho[j] for j in range(4)) - PT/den))
check("sum_j alpha_{T,j} e_j(k) rho_j(k) = -Q_T(k)/((3k-1)(3k-2))", zero(sum(aTj[j]*e[j]*rho[j] for j in range(4)) + QT/den))
check("T = 2:  P_2 = -(77k^2-53k+10),  Q_2 = (187k-59)/4 + 3/(2k),  alpha_2 = 3(m^3-2m^2+2m-2)",
      sp.expand(PT.subs(T, 2) + 77*k**2-53*k+10) == 0 and zero(QT.subs(T, 2) - (R(187, 4)*k - R(59, 4) + R(3, 2)/k))
      and sp.expand(aT.subs(T, 2) - 3*(m**3-2*m**2+2*m-2)) == 0)
check("T = -1: P_{-1} = 415k^2-343k+62,  Q_{-1} = -(581k^2-229k-6)/(4k)   (Sun's Conjecture 4.23, eq. (4.25))",
      sp.expand(PT.subs(T, -1) - (415*k**2-343*k+62)) == 0 and zero(QT.subs(T, -1) + (581*k**2-229*k-6)/(4*k)))
Li = lambda z: mp.polylog(2, z)
PTf = sp.lambdify((k, T), PT, 'mpmath'); QTf = sp.lambdify((k, T), QT, 'mpmath')
def fam(Tv):
    c_ = Tv*(1-Tv)**3; tot = 0; n = 1
    while True:
        term = (PTf(n, Tv)*(mp.harmonic(4*n-1)-mp.harmonic(n-1)) + QTf(n, Tv))/(n*(3*n-1)*(3*n-2)*mp.binomial(4*n, n)*c_**n)
        tot += term; n += 1
        if abs(term) < mp.mpf(10)**-40 and n > 8: return tot
for Tv in (mp.mpf(2), mp.mpf(-1), mp.mpf(3), mp.mpf(3)/2, mp.mpf(-1)/5, mp.mpc(0.5, 0.6), mp.mpc(1, 1), mp.mpc(0.3, -0.9), mp.mpc(-2, 3)):
    check("[num] family at T = %s (|T(1-T)^3| = %s): S(T) = 3 Li_2(1/T)" % (mp.nstr(Tv, 3), mp.nstr(abs(Tv*(1-Tv)**3), 4)), small(fam(Tv) - 3*Li(1/Tv)))

print("== Section 4: Theorem A, exact identities")
P = 77*k**2 - 53*k + 10
astar = 3*(m**3-2*m**2+2*m-2)
aj = [astar.coeff(m, j) for j in range(4)]
check("1 - z = (2+mu)/2 = -(m+1)(m^3-2m^2+2m-2)/2;  3(1-z)/(1+m) = -alpha/2", sp.expand((2+mu)/2 + (m+1)*(m**3-2*m**2+2*m-2)/2) == 0
      and zero(3*((2+mu)/2)/(1+m) + astar/2))
check("(4.1): sum_j alpha_j rho_j = -P(k)/den", zero(sum(aj[j]*rho[j] for j in range(4)) + P/den))
zq, rq = sp.div(sp.Poly((2+mu)/2, m), sp.Poly(1+m, m))
exact_tel = True
for n in range(1, 21):
    integrand = sp.Poly(sp.expand((-mu/2)**(n-1)*zq.as_expr()), m)
    val = sum(cf/(mon[0]+1) for mon, cf in integrand.terms())
    exact_tel &= (3*val == -R(77*n*n-53*n+10)*R(-1, 2)**n/(n*comb(4*n, n)*(3*n-1)*(3*n-2)))
check("(4.1) in exact rational arithmetic: 3 int_0^1 z^(k-1)(1-z)/(1+m) dm = -P(k) t_k, k = 1..20", rq.is_zero and exact_tel)
check("(4.2): (209k^2-113k+18)/(2k den) = 9/(2k) + (64k-16)/den;  (64k-16)/den = 18 rho_0 - 24 rho_1",
      zero((209*k**2-113*k+18)/(2*k*den) - R(9, 2)/k - (64*k-16)/den) and zero(18*rho[0]-24*rho[1] - (64*k-16)/den))
ms = 1/(1+2*t**2); yy = t/(1+2*t**2)**2; dm = sp.diff(ms, t)
check("substitution m = 1/(1+2t^2): mu/2 = y^2, dm/(1+m), dm/(1-m)",
      zero(mu.subs(m, ms)/2 - yy**2) and zero(-dm/(1+ms) - 2*t/((1+2*t**2)*(1+t**2))) and zero(-dm/(1-ms) - 2/(t*(1+2*t**2))))
r = sp.cancel((24*ms-18)/(2+mu.subs(m, ms))*(-dm))
thp = sp.cancel(sp.diff(yy, t)/(1+yy**2))
check("(4.7): r(t) = 12 t theta'(t)", zero(r - 12*t*thp))
U = 4*t**3*(t+I)/(1+2*t**2)**2
h = -3*t/((1+2*t**2)*(1+t**2)) + 9/(t*(1+2*t**2))
ReU = 3/t + t/(1+t**2) - 8*t/(1+2*t**2)
check("(4.10): 1 + i y = (1 + i t)(1 - U)", zero(1 + I*yy - (1+I*t)*(1-U)))
check("(4.11): U'/U = 3/t + 1/(t+i) - 8t/(1+2t^2) = Re + i Im with Re = h/3, Im = -1/(1+t^2) = (1+2t^2)/(1+t^2) - 2",
      zero(sp.diff(U, t)/U - (3/t + 1/(t+I) - 8*t/(1+2*t**2))) and zero(3/t + 1/(t+I) - 8*t/(1+2*t**2) - ReU + I/(1+t**2))
      and zero(3*ReU - h) and zero(h - (9/t + 3*t/(1+t**2) - 24*t/(1+2*t**2))))
check("(4.12): (1+2t^2)^4 - 16t^6(t^2+1) = 1+8t^2+24t^4+16t^6;  d|U|^2/dt = 32t^5(2t^2+3)/(1+2t^2)^5 > 0",
      sp.expand((1+2*t**2)**4 - 16*t**6*(t**2+1) - (1+8*t**2+24*t**4+16*t**6)) == 0
      and zero(sp.diff(16*t**6*(t**2+1)/(1+2*t**2)**4, t) - 32*t**5*(2*t**2+3)/(1+2*t**2)**5))
check("L' = i y'/(1+iy) has real part ell'/2 and imaginary part theta'", zero(I*sp.diff(yy, t)/(1+I*yy) - (sp.diff(sp.log(1+yy**2), t)/2 + I*thp)))
check("y = t^2: (1/2)[3/t + t/(1+t^2) - 8t/(1+2t^2)] dt = (1/4)[3/y + 1/(1+y) - 4/(y+1/2)] dy",
      zero(ReU/2 - R(1, 4)*(3/y + 1/(1+y) - 4/(y+R(1, 2))).subs(y, t**2)*2*t))
H4, H2, H1 = sp.symbols('H4 H2 H1')
s23 = P*(H2-H1) - (209*k**2-113*k+18)/(2*k); s24 = P*(2*H4-H2-H1) + 11*k - 27 + 6/k; sA = -P*(H4-H1) + R(187, 4)*k - R(59, 4) + R(3, 2)/k
check("Section 4.6: [summand (4.23)] + [summand (4.24)] + 2 [summand S_A] = 0 identically", zero(s23 + s24 + 2*sA))

print("== Section 4: Theorem A, numerics (40 digits)")
xq = mp.mpf(-1)/2; N = 120
B = lambda n: mp.beta(n, 3*n+1)
Pn = lambda n: 77*n*n-53*n+10; dn = lambda n: (3*n-1)*(3*n-2); H = mp.harmonic
S423 = sum((Pn(n)*(H(2*n-1)-H(n-1)) - mp.mpf(209*n*n-113*n+18)/(2*n))*xq**n*B(n)/dn(n) for n in range(1, N))
S424 = sum((Pn(n)*(2*H(4*n-1)-H(2*n-1)-H(n-1)) + 11*n - 27 + mp.mpf(6)/n)*xq**n*B(n)/dn(n) for n in range(1, N))
SA = sum((-Pn(n)*(H(4*n-1)-H(n-1)) + mp.mpf(187*n-59)/4 + mp.mpf(3)/(2*n))*xq**n*B(n)/dn(n) for n in range(1, N))
check("[num] (4.23) = 3 log^2 2;  (4.24) = -pi^2/2;  S_A = 3 Li_2(1/2) = pi^2/4 - (3/2) log^2 2;  (4.23)+(4.24)+2S_A = 0",
      small(S423 - 3*mp.log(2)**2) and small(S424 + mp.pi**2/2) and small(SA - 3*Li(mp.mpf(1)/2))
      and small(SA - (mp.pi**2/4 - 1.5*mp.log(2)**2)) and small(S423 + S424 + 2*SA))
th = lambda s: mp.atan(s/(1+2*s*s)**2); el = lambda s: mp.log(1+s*s/(1+2*s*s)**4)
pts = [0, mp.mpf(1)/4, 1, 4, 30, mp.inf]
bn = lambda n: mp.quad(lambda mm: (-mm**3*(1-mm)/2)**n/(1+mm), [0, mp.mpf(3)/4, 1])
bs = [bn(n) for n in range(0, 30)]
check("[num] |b_n| <= (27/512)^n log 2  (n < 30)", all(abs(bs[n]) <= (mp.mpf(27)/512)**n*mp.log(2) for n in range(30)))
Y1s = sum(bs[n]/(2*n+1) for n in range(30)); Lam0s = sum(bs[n]/n for n in range(1, 30))
L0s = sum(xq**n*B(n)/n for n in range(1, N)); R1s = sum((64*n-16)*xq**n*B(n)/dn(n) for n in range(1, N))
check("[num] (4.4): (4.23) = -3 Y_1 + (3/2) Lambda_0 - (9/2) L_0 - R_1", small(S423 - (-3*Y1s + 1.5*Lam0s - 4.5*L0s - R1s)))
Y1 = 2*mp.quad(lambda s: th(s)*(1+2*s*s)/(1+s*s), pts)
Lam0 = -mp.quad(lambda s: el(s)*2*s/((1+2*s*s)*(1+s*s)), pts)
L0 = -mp.quad(lambda s: el(s)*2/(s*(1+2*s*s)), pts)
rf = sp.lambdify(t, r, 'mpmath'); R1 = mp.quad(rf, pts)
check("[num] Y_1, Lambda_0, L_0, R_1: series = t-integrals", small(Y1-Y1s) and small(Lam0-Lam0s) and small(L0-L0s) and small(R1-R1s),
      "Y1 = %s, Lam0 = %s, L0 = %s, R1 = %s" % tuple(mp.nstr(v, 12) for v in (Y1, Lam0, L0, R1)))
hf = lambda s: -3*s/((1+2*s*s)*(1+s*s)) + 9/(s*(1+2*s*s))
G = lambda s: -6*th(s)*(1+2*s*s)/(1+s*s) + el(s)*hf(s) - rf(s)
check("[num] (4.8): int_0^inf G dt = (4.23)", small(mp.quad(G, pts) - S423))
Uf = lambda s: 4*s**3*(s+1j)/(1+2*s*s)**2
Fex = lambda s: -6*Li(Uf(s)) + 12j*s*mp.log(1+1j*s/(1+2*s*s)**2)
rem = lambda s: 6*(0.5*mp.log(1+s*s)*(3/s + s/(1+s*s) - 8*s/(1+2*s*s)) + mp.atan(s)/(1+s*s))
check("[num] branches: U(t) in the open first quadrant and unit disc; Log(1-U) = Log(1+iy) - Log(1+it)  (12 sample points)",
      all(mp.re(Uf(s)) > 0 and mp.im(Uf(s)) > 0 and abs(Uf(s)) < 1 and
          small(mp.log(1-Uf(s)) - mp.log(1+1j*s/(1+2*s*s)**2) + mp.log(1+1j*s)) for s in [mp.mpf(10)**j for j in mp.linspace(-3, 3, 12)]))
check("[num] (4.15) pointwise: G = Re d/dt[-6 Li_2(U) + 12 i t L] + remainder  (t = 0.3, 1.7, 9; numerical derivative)",
      all(abs(G(s0) - mp.re(mp.diff(Fex, s0)) - rem(s0)) < mp.mpf(10)**-25 for s0 in (mp.mpf('0.3'), mp.mpf('1.7'), mp.mpf(9))))
win = [mp.mpf(1)/100, mp.mpf(1)/4, mp.mpf(1), mp.mpf(4), mp.mpf(30), mp.mpf(200)]
check("[num] (4.15) integrated over [0.01, 200]", small(mp.quad(G, win) - mp.re(Fex(win[-1]) - Fex(win[0])) - mp.quad(rem, win)))
check("[num] boundary: Re F(t) -> 0 (t -> 0), -> -pi^2 (t -> inf)", abs(mp.re(Fex(mp.mpf(10)**-15))) < mp.mpf(10)**-12 and abs(mp.re(Fex(mp.mpf(10)**15)) + mp.pi**2) < mp.mpf(10)**-12)
check("[num] int_0^inf remainder = pi^2 + 3 log^2 2", small(mp.quad(rem, pts) - (mp.pi**2 + 3*mp.log(2)**2)))
Hc = lambda b: mp.quad(lambda z: mp.log(1+z)*(1/(z+b) - 1/(z+1)), [0, 1, 10, mp.inf])
check("[num] int arctan t/(1+t^2) = pi^2/8;  H(b) = Li_2(1-b) for b = 0, 0.2, 0.5",
      small(mp.quad(lambda s: mp.atan(s)/(1+s*s), [0, 1, mp.inf]) - mp.pi**2/8) and small(Hc(0) - mp.pi**2/6)
      and small(Hc(mp.mpf('0.2')) - Li(mp.mpf('0.8'))) and small(Hc(mp.mpf('0.5')) - Li(mp.mpf('0.5'))))
print("== Remark 4.1 (numerical observation, NOT proved)")
T32 = sum(((-15*n*n+12*n-3)*(2*H(4*n-1)-H(2*n-1)-H(n-1)) + 6 - 6*n)/(n*dn(n)*mp.binomial(4*n, n)*(-mp.mpf(3)/16)**n) for n in range(1, 230))
check("[num] T = 3/2: sum [(-15k^2+12k-3)(2H_{4k-1}-H_{2k-1}-H_{k-1}) + 6 - 6k]/(k(3k-1)(3k-2)C(4k,k)(-3/16)^k) = (7pi^2 + 24 log2 log3 - 21 log^2 3 - 24 Li_2(1/3))/6 to 38 digits",
      abs(T32 - (7*mp.pi**2 + 24*mp.log(2)*mp.log(3) - 21*mp.log(3)**2 - 24*Li(mp.mpf(1)/3))/6) < mp.mpf(10)**-38)

print("verify_A.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
