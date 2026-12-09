#!/usr/bin/env python3
"""
Verification of Theorem 2 (the one-parameter family) of paper/sun423.tex:

    S(T) := sum_{k>=1} [ P_T(k)(H_{4k-1}-H_{k-1}) + Q_T(k) ]
                       / ( k(3k-1)(3k-2) binom(4k,k) (T(1-T)^3)^k )  =  3 Li_2(1/T)
    for all complex T with |T(1-T)^3| > 27/256.

Part 1: every certificate identity, exactly, as an identity of rational functions in
        Q(T)(k,a) resp. Q(T)(t)  (T is a symbol).
Part 2: the specialisations T = -1 (Sun's Conjecture 4.23), T = 2, T = i/sqrt(3).
Part 3: numerics (45 digits) at several real and complex T, including points close
        to the boundary of the domain, and divergence outside the domain.

Requires: sympy, mpmath.
"""
import sys
import sympy as sp
import mpmath as mp

R = sp.Rational
T, k, a, t = sp.symbols('T k a t')
ok = True
def check(name, cond, info=""):
    global ok
    ok &= bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""))
def zero(e):
    return sp.cancel(sp.together(e)) == 0

# ------------------------------------------------------------------ data of the proof (as printed in the paper)
w = T*(1-T)**3
x = 1/w
A16 = 16*T**2 - 40*T + 27
PT = -(4*T-1)*A16*k**2 + (48*T**3-140*T**2+128*T-27)*k - 2*(4*T**3-12*T**2+12*T-3)
QT = ((8*T+1)*A16*k - (48*T**3-128*T**2+80*T+27))/4 + R(3, 2)/k
den = 3*k*(3*k-1)*(3*k-2)
s = -R(9, 25)*T*(T-1)*(10*(8*T-5)*k - 20*T + a*(27*(4*T-5)*k - 42*T + 60))
p0 = (-2*(4*T-1)**2*(8*T-5)*A16*k**2 + 2*(1536*T**5-5248*T**4+6528*T**3-3456*T**2+478*T+135)*k)/(15*(T-1)**2) \
     - R(4, 15)*(128*T**3-168*T**2+60*T-15)
p1 = (-27*(4*T-5)*(4*T-1)**2*A16*k**2 + (4096*T**5-32128*T**4+71808*T**3-63616*T**2+15898*T+3375)*k
      + 2*(1632*T**5-2456*T**4-2424*T**3+5688*T**2-3250*T+675))/(75*(T-1)**2)
c = -(128*T**3-168*T**2+60*T-15)/15
s2 = R(18, 5)*T*(T-1)*(9*(2*T-1)*k - 5*T - 1)
p2 = (18*(2*T-1)*(4*T-1)**2*A16*k**2 - 2*(3584*T**5-11648*T**4+13440*T**3-6272*T**2+545*T+270)*k)/(15*(T-1)**2) \
     + R(32, 15)*T*(T-1)*(30*T+13)
dG1 = 27*(22*T-25)/(25*(T-1)**2)
G2_1 = -18*(13*T-10)/(5*(T-1)**2)
kappa = -4*T*(T-1)*(336*T-275)/75
Delta = w - t*(1-t)**3
cubic = t**3 + (T-3)*t**2 + (T**2-3*T+3)*t + (T-1)**3
v = [T*(T-1)**3*(384*T**5-1312*T**4+1632*T**3-864*T**2-2*T+135),
     2*T*(721*T**4-2643*T**3+3603*T**2-2161*T+507),
     -3*(1088*T**5-3919*T**4+5229*T**3-3053*T**2+823*T-25),
     12*(240*T**5-855*T**4+1125*T**3-645*T**2+274*T-30),
     -2*(448*T**5-1584*T**4+2064*T**3-1168*T**2+1596*T-345),
     6*(393*T-110), -3*(352*T-105), 12*(16*T-5)]
y = [T*(T-1)**3*(11264*T**5-41792*T**4+57792*T**3-35264*T**2+2708*T+4725),
     2*(24886*T**5-94708*T**4+134808*T**3-85036*T**2+21292*T-675),
     -3*(37248*T**5-140769*T**4+198819*T**3-124323*T**2+35473*T-3775),
     12*(8080*T**5-30415*T**4+42765*T**3-26605*T**2+11049*T-2975),
     -2*(14848*T**5-55744*T**4+78144*T**3-48448*T**2+56296*T-28275),
     6*(12638*T-8075), -3*(11072*T-7175), 12*(496*T-325)]
NV = sum(vj*t**j for j, vj in enumerate(v))
N3 = sum(yj*t**j for j, yj in enumerate(y))
V = -2*T*(T-1)*NV/(15*Delta**2)
V3 = -T*(T-1)*N3/(75*Delta**2)

print("== Part 1: exact identities, symbolic in T")
ratio = (k+a)*(3*k+1)*(3*k+2)*(3*k+3)/((4*k+a+1)*(4*k+a+2)*(4*k+a+3)*(4*k+a+4))
g = (4*k+a-3)*(4*k+a-2)*(4*k+a-1)*(4*k+a)*s/den
check("256 w - 27 = -(4T-1)^2 (16T^2-40T+27)", sp.expand(256*w - 27 + (4*T-1)**2*A16) == 0)
check("g(k+1,a) B_{k+1}(a)/B_k(a) = (k+a) s(k+1,a)", zero(g.subs(k, k+1)*ratio - (k+a)*s.subs(k, k+1)))
p = PT*(4*k+a)/den - x*(k+a)*s.subs(k, k+1) + g
check("p(k,0) = p0(k)   (polynomial in k)", zero(p.subs(a, 0) - p0))
check("d/da p(k,a)|_{a=0} = p1(k) + c/k", zero(sp.diff(p, a).subs(a, 0) - p1 - c/k))
G1 = sp.cancel(g.subs(k, 1)*x*6/((a+1)*(a+2)*(a+3)*(a+4)))
check("G(1,a) = 9((66T-75)a + 60T - 50)/(25(T-1)^2)", zero(G1 - 9*((66*T-75)*a + 60*T - 50)/(25*(T-1)**2)))
check("dG1 := + d/da G(1,a)|_{a=0} = 27(22T-25)/(25(T-1)^2)", zero(sp.diff(G1, a).subs(a, 0) - dG1))
g2 = 4*(4*k-1)*(4*k-2)*(4*k-3)*s2/(3*(3*k-1)*(3*k-2))
check("g2(k+1) B_{k+1}(0)/B_k(0) = k s2(k+1)", zero(g2.subs(k, k+1)*ratio.subs(a, 0) - k*s2.subs(k, k+1)))
check("4 Q_T(k)/(3(3k-1)(3k-2)) = p2(k) + 1/k + x k s2(k+1) - g2(k)",
      zero(4*QT/(3*(3*k-1)*(3*k-2)) - (p2 + 1/k + x*k*s2.subs(k, k+1) - g2)))
check("G2(1) = g2(1) x B_1(0) = -18(13T-10)/(5(T-1)^2)", zero(g2.subs(k, 1)*x*R(1, 4) - G2_1))
u = x*t*(1-t)**3
D = 1 - u
def W(q):
    co = sp.Poly(sp.expand(q), k).all_coeffs()[::-1]
    sig = [u/(1-u), u/(1-u)**2, u*(1+u)/(1-u)**3]
    return sum(cj*sj for cj, sj in zip(co, sig))/t
L = -W(p0) + (1-c)*sp.diff(D, t)/D
M = W(p2 - p1)
check("Delta = T(1-T)^3 - t(1-t)^3 = (t-T) * cubic = w D", sp.expand(Delta - (t-T)*cubic) == 0 and zero(Delta - w*D))
check("Delta(0) = Delta(1) = w,  Delta(T) = 0",
      sp.expand(Delta.subs(t, 0)-w) == 0 and sp.expand(Delta.subs(t, 1)-w) == 0 and sp.expand(Delta.subs(t, T)) == 0)
check("L = V' + 4/(t-T)", zero(L - sp.diff(V, t) - 4/(t-T)))
V0 = sp.cancel(V.subs(t, 0))
check("V(0) = -2(384T^5-1312T^4+1632T^3-864T^2-2T+135)/(15(T-1)^2)",
      zero(V0 + 2*(384*T**5-1312*T**4+1632*T**3-864*T**2-2*T+135)/(15*(T-1)**2)))
check("M - (V-V(0))/t = V3' + kappa Delta'/Delta",
      zero(M - (V-V0)/t - sp.diff(V3, t) - kappa*sp.diff(Delta, t)/Delta))
check("V3(0) = -(11264T^5-41792T^4+57792T^3-35264T^2+2708T+4725)/(75(T-1)^2),  V3(1) = -64T(T-1)(176T-125)/75",
      zero(V3.subs(t, 0) + (11264*T**5-41792*T**4+57792*T**3-35264*T**2+2708*T+4725)/(75*(T-1)**2))
      and zero(V3.subs(t, 1) + 64*T*(T-1)*(176*T-125)/75))
check("rational remainder V3(1) - V3(0) + dG1 - G2(1) = 0", zero(V3.subs(t, 1) - V3.subs(t, 0) + dG1 - G2_1))

print("== Part 2: specialisations")
h = sp.Symbol('h', real=True)           # h stands for H_{4k-1} - H_{k-1}
kp = sp.Symbol('k', positive=True)
num_T = lambda T0: (PT*h + QT).subs(T, T0).subs(k, kp)
check("T = -1: w = -8 and the numerator is Sun's (415k^2-343k+62)h - (581k^2-229k-6)/(4k)",
      w.subs(T, -1) == -8 and sp.simplify(num_T(-1) - ((415*kp**2-343*kp+62)*h - (581*kp**2-229*kp-6)/(4*kp))) == 0)
check("T = -1: certificates specialise to those of Theorem 1 (s, p0, p1, c, s2, p2, dG1, G2(1), kappa)",
      sp.expand(s.subs(T, -1) - ((468*k-72)/5 + a*(4374*k-1836)/25)) == 0
      and sp.expand(p0.subs(T, -1) - (R(5395, 6)*k**2 - R(17111, 30)*k + R(1484, 15))) == 0
      and sp.expand(p1.subs(T, -1) - (R(6723, 4)*k**2 - R(184171, 300)*k + R(7949, 150))) == 0
      and c.subs(T, -1) == R(371, 15) and sp.expand(s2.subs(T, -1) - (144-972*k)/5) == 0
      and sp.expand(p2.subs(T, -1) - (-R(3735, 2)*k**2 + R(35219, 30)*k - R(1088, 15))) == 0
      and dG1.subs(T, -1) == R(-1269, 100) and G2_1.subs(T, -1) == R(207, 10) and kappa.subs(T, -1) == R(4888, 75))
check("T = -1: V, V3 specialise to those of Theorem 1",
      zero(V.subs(T, -1) - 4*(252*t**7-1371*t**6+3018*t**5-14410*t**4+38028*t**3-42411*t**2+19270*t+32440)/(15*((t+1)*(t**3-4*t**2+7*t-8))**2))
      and zero(V3.subs(T, -1) - 2*(9852*t**7-54741*t**6+124278*t**5-563510*t**4+1462668*t**3-1621221*t**2+722810*t+1152760)/(75*((t+1)*(t**3-4*t**2+7*t-8))**2)))
H2, H4, Hk = sp.symbols('H2 H4 Hk')      # H_{2k-1}, H_{4k-1}, H_{k-1}
P21 = 77*k**2 - 53*k + 10
sun423 = P21*(H2-Hk) - (209*k**2-113*k+18)/(2*k)
sun424 = P21*(2*H4-H2-Hk) + 11*k - 27 + 6/k
ours2 = (PT*(H4-Hk) + QT).subs(T, 2)
check("T = 2: w = -2, P_2 = -(77k^2-53k+10), Q_2 = (187k-59)/4 + 3/(2k)",
      w.subs(T, 2) == -2 and sp.expand(PT.subs(T, 2) + P21) == 0 and zero(QT.subs(T, 2) - ((187*k-59)/4 + R(3, 2)/k)))
check("T = 2: [summand of Sun (4.23)] + [summand of Sun (4.24)] = -2 [summand of S(2)]", zero(sun423 + sun424 + 2*ours2))
check("T = 2: -6 Li_2(1/2) = 3 log^2 2 - pi^2/2   (using Li_2(1/2) = pi^2/12 - log^2(2)/2)",
      sp.simplify(-6*(sp.pi**2/12 - sp.log(2)**2/2) - (3*sp.log(2)**2 - sp.pi**2/2)) == 0)
T0 = sp.I/sp.sqrt(3)
E = sp.expand(num_T(T0))
check("T = i/sqrt3: w = 8/9", sp.simplify(w.subs(T, T0) - R(8, 9)) == 0)
check("T = i/sqrt3: Im numerator = -(4 sqrt3/9) [ (95k^2-84k+16) h - 25k + 12 ]",
      sp.simplify(sp.im(E) + 4*sp.sqrt(3)/9*((95*kp**2-84*kp+16)*h - 25*kp + 12)) == 0)
check("T = i/sqrt3: Re numerator = -(1/3) [ (95k^2-59k+6) h - (385k^2-209k+18)/(4k) ]",
      sp.simplify(sp.re(E) + R(1, 3)*((95*kp**2-59*kp+6)*h - (385*kp**2-209*kp+18)/(4*kp))) == 0)

print("== Part 3: numerics")
mp.mp.dps = 60
C0 = mp.mpf(27)/256
def series(Tv, tol=mp.mpf(10)**-55, maxk=10**6):
    Tv = mp.mpmathify(Tv); wv = Tv*(1-Tv)**3
    Av = 16*Tv**2 - 40*Tv + 27
    P = (-(4*Tv-1)*Av, 48*Tv**3-140*Tv**2+128*Tv-27, -2*(4*Tv**3-12*Tv**2+12*Tv-3))
    Qc = ((8*Tv+1)*Av/4, -(48*Tv**3-128*Tv**2+80*Tv+27)/4)
    r = 1/(4*wv); hh = mp.mpf(11)/6; ssum = mp.mpc(0); n = 1
    while True:
        term = ((P[0]*n*n + P[1]*n + P[2])*hh + Qc[0]*n + Qc[1] + mp.mpf(3)/(2*n))*r/(n*(3*n-1)*(3*n-2))
        ssum += term
        if (abs(term) < tol and n > 20) or n >= maxk:
            return ssum, n, abs(term)
        hh += mp.mpf(1)/(4*n) + mp.mpf(1)/(4*n+1) + mp.mpf(1)/(4*n+2) + mp.mpf(1)/(4*n+3) - mp.mpf(1)/n
        r *= mp.mpf((n+1)*(3*n+3)*(3*n+2)*(3*n+1))/((4*n+4)*(4*n+3)*(4*n+2)*(4*n+1))/wv
        n += 1
tests = [("T = -1 (Sun's Conjecture 4.23)", -1), ("T = 2", 2), ("T = i/sqrt3", mp.mpc(0, 1)/mp.sqrt(3)),
         ("T = 3", 3), ("T = -2", -2), ("T = 3/2", mp.mpf(3)/2), ("T = -1/2", mp.mpf(-1)/2), ("T = 1+i", mp.mpc(1, 1)),
         ("T = 3i", mp.mpc(0, 3)), ("T = 1/4+i/10", mp.mpc(0.25, mp.mpf(1)/10)), ("T = 1/2+i/2", mp.mpc(0.5, 0.5)),
         ("T = 0.11i (near boundary)", mp.mpc(0, mp.mpf('0.11'))), ("T = 1.43 (near boundary)", mp.mpf('1.43')),
         ("T = -0.085 (near boundary)", mp.mpf('-0.085')), ("T = -50+20i", mp.mpc(-50, 20))]
for name, Tv in tests:
    Tv = mp.mpmathify(Tv)
    rho = C0/abs(Tv*(1-Tv)**3)
    sv, n, last = series(Tv)
    d = abs(sv - 3*mp.polylog(2, 1/Tv))
    d2 = abs(mp.quad(lambda z: mp.log(z)/(z-Tv), mp.linspace(0, 1, 9)) - mp.polylog(2, 1/Tv))
    check("%-32s S(T) = 3 Li_2(1/T) and int_0^1 log t/(t-T) dt = Li_2(1/T)" % name, rho < 1 and d < mp.mpf(10)**-45 and d2 < mp.mpf(10)**-45,
          "27/(256|w|) = %s, %d terms, |S-3Li2| = %s" % (mp.nstr(rho, 4), n, mp.nstr(d, 3)))
for name, Tv in [("T = 1.2", mp.mpf('1.2')), ("T = 1/2", mp.mpf('0.5'))]:
    rho = C0/abs(Tv*(1-Tv)**3)
    _, _, last = series(Tv, tol=0, maxk=200)
    check("%-32s outside the domain (27/(256|w|) = %s > 1): terms do not tend to 0" % (name, mp.nstr(rho, 4)), rho > 1 and last > 1,
          "|term_200| = " + mp.nstr(last, 3))
# closed forms used in the corollaries
K = (mp.polygamma(1, mp.mpf(1)/3) - mp.polygamma(1, mp.mpf(2)/3))/9         # L(2, chi_{-3})
z = mp.mpc(0, -mp.sqrt(3))
check("Im Li_2(-i sqrt3) = -(pi/6) log 3 - (5 sqrt3/8) K,   Re Li_2(-i sqrt3) = Li_2(-3)/4",
      abs(mp.polylog(2, z).imag + mp.pi*mp.log(3)/6 + 5*mp.sqrt(3)/8*K) < mp.mpf(10)**-45
      and abs(mp.polylog(2, z).real - mp.polylog(2, -3)/4) < mp.mpf(10)**-45)
def plain(num, xv, N=4000):
    tot = mp.mpf(0); r = mp.mpf(xv)/4
    for n in range(1, N):
        tot += num(n)*r/(n*(3*n-1)*(3*n-2))
        r *= mp.mpf((n+1)*(3*n+3)*(3*n+2)*(3*n+1))/((4*n+4)*(4*n+3)*(4*n+2)*(4*n+1))*xv
    return tot
Hm = mp.harmonic
P21m = lambda n: 77*n*n - 53*n + 10
s423 = plain(lambda n: P21m(n)*(Hm(2*n-1)-Hm(n-1)) - mp.mpf(209*n*n-113*n+18)/(2*n), mp.mpf(-1)/2, 200)
s424 = plain(lambda n: P21m(n)*(2*Hm(4*n-1)-Hm(2*n-1)-Hm(n-1)) + 11*n - 27 + mp.mpf(6)/n, mp.mpf(-1)/2, 200)
check("Corollary (T=2): Sun's (4.23) + (4.24) series sum to 3 log^2 2 - pi^2/2",
      abs(s423 + s424 - (3*mp.log(2)**2 - mp.pi**2/2)) < mp.mpf(10)**-45)
check("   (numerical only, NOT proved here: (4.23) = 3 log^2 2 and (4.24) = -pi^2/2 individually)",
      abs(s423 - 3*mp.log(2)**2) < mp.mpf(10)**-45 and abs(s424 + mp.pi**2/2) < mp.mpf(10)**-45)
hm = lambda n: Hm(4*n-1) - Hm(n-1)
s419 = plain(lambda n: (95*n*n-84*n+16)*hm(n) - 25*n + 12, mp.mpf(9)/8)*8/9
sre = plain(lambda n: (95*n*n-59*n+6)*hm(n) - mp.mpf(385*n*n-209*n+18)/(4*n), mp.mpf(9)/8)*8/9
check("Corollary (T=i/sqrt3, Im): Sun's (4.19) series = pi log 3/sqrt3 + 15K/4",
      abs(s419 - (mp.pi*mp.log(3)/mp.sqrt(3) + 15*K/4)) < mp.mpf(10)**-45)
check("Corollary (T=i/sqrt3, Re): companion series = -2 Li_2(-3)", abs(sre + 2*mp.polylog(2, -3)) < mp.mpf(10)**-45)

print("verify_family.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
