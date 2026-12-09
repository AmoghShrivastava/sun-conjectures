#!/usr/bin/env python3
"""
paper_check.py -- guard against transcription errors in paper/sun423.tex.

Every certificate formula in the LaTeX source is enclosed between the comment lines
    %%CHECK name
    ...
    %%END
This script extracts the TeX between the markers, converts it to a sympy expression with a
small TeX-to-expression translator, and then asserts EVERY certificate identity of the
paper from the formulas exactly as they are typeset.  Formulas that are displayed in the
paper outside such markers are checked through lit(): the literal TeX string must occur in
the source, and it is parsed by the same translator.

Usage:  python3 paper_check.py [path/to/sun423.tex]
Requires: sympy, mpmath.  Exits nonzero on any failure.
"""
import os
import re
import sys
import sympy as sp
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
TEX = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "paper", "sun423.tex")
SRC = open(TEX, encoding="utf-8").read()

R = sp.Rational
T, k, a, t = sp.symbols('T k a t')
SYMS = {'T': T, 'k': k, 'a': a, 't': t}
ok = True
def check(name, cond, info=""):
    global ok
    ok &= bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""))
def zero(e):
    return sp.cancel(sp.together(e)) == 0

# ------------------------------------------------------------------ TeX -> sympy
def _group(s, i):
    """s[i] == '{'; return (content, index after the matching '}')."""
    assert s[i] == '{', (s, i)
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '{': depth += 1
        elif s[j] == '}':
            depth -= 1
            if depth == 0:
                return s[i+1:j], j+1
    raise ValueError("unbalanced braces: " + s)
def _fracs(s):
    while True:
        m = re.search(r'\\[dt]?frac', s)
        if not m: return s
        num, j = _group(s, m.end()); den, j2 = _group(s, j)
        s = s[:m.start()] + "((" + num + ")/(" + den + "))" + s[j2:]
def tex2sympy(src):
    s = src
    for junk in (r'\\\\', r'\\,', r'\;', r'\\!', r'\\qquad', r'\\quad', r'\\notag', r'\\bigl', r'\\bigr', r'\\Bigl', r'\\Bigr',
                 r'\\left', r'\\right', r'&', r'\s+'):
        s = re.sub(junk, '', s)
    s = s.replace(r'\cdot', '*')
    s = _fracs(s)
    s = re.sub(r'\^\{([^{}]*)\}', r'**(\1)', s)
    s = re.sub(r'\^(\d)', r'**\1', s)
    assert '\\' not in s and '{' not in s and '}' not in s, "untranslated TeX: " + s
    toks = re.findall(r'\d+|\*\*|[A-Za-z]|[-+*/()]', s)
    assert ''.join(toks) == s, "untokenisable: " + s
    out = []
    for tk in toks:
        if out:
            prev = out[-1]
            left = prev.isdigit() or prev.isalpha() or prev == ')'
            right = tk.isdigit() or tk.isalpha() or tk == '('
            if left and right: out.append('*')
        if tk.isalpha(): assert tk in SYMS, "unknown symbol %r in %r" % (tk, src)
        out.append(tk)
    return sp.sympify(''.join(out), locals=SYMS, rational=True)

FR = {m.group(1): m.group(2) for m in re.finditer(r'^%%CHECK (\w+)\n(.*?)\n%%END', SRC, re.S | re.M)}
print("extracted %d marked formulas from %s" % (len(FR), os.path.relpath(TEX, HERE)))
E = {name: tex2sympy(body) for name, body in FR.items()}
def lit(texstr):
    """A formula displayed outside the markers: must literally occur in the source."""
    global ok
    if texstr not in SRC:
        ok = False
        print("FAIL  literal not found in the TeX source: " + texstr)
    return tex2sympy(texstr)
expected = ("PT QT s p0 p1 c G1a delta s2 p2 G21 NV N3 kappa V0 V30 V31 sT s2T p0T p1T p2T cT G1aT deltaT G21T "
            "kappaT V0T V31T V30T dPnum dLnum cP cL Anum A2num " + " ".join("v%d y%d" % (j, j) for j in range(8))).split()
check("all %d expected marked formulas are present, and no others" % len(expected), sorted(expected) == sorted(FR))

# ------------------------------------------------------------------ common definitions (Section 2)
den = 3*k*(3*k-1)*(3*k-2)
ratio = (k+a)*(3*k+1)*(3*k+2)*(3*k+3)/((4*k+a+1)*(4*k+a+2)*(4*k+a+3)*(4*k+a+4))        # Lemma 2.1(iii)
B = lambda kk, aa: sp.gamma(kk+aa)*sp.gamma(3*kk+1)/sp.gamma(4*kk+aa+1)
tau = sp.gamma(k+a)*sp.gamma(3*k-2)/sp.gamma(4*k+a)
U = sp.Symbol('U')
sig = [U/(1-U), U/(1-U)**2, U*(1+U)/(1-U)**3, U*(1+4*U+U**2)/(1-U)**4]

print("== Section 2 (preliminaries)")
check("Lemma 2.1(iii): ratio B_{k+1}(a)/B_k(a)", sp.simplify(sp.gammasimp(B(k+1, a)/B(k, a)) - ratio) == 0)
check("Lemma 2.1(v): tau_k(a) = (4k+a) B_k(a)/(3k(3k-1)(3k-2))", sp.simplify(sp.gammasimp(tau/B(k, a)) - (4*k+a)/den) == 0)
check("Lemma 2.1(i): B_k(0) = (k-1)!(3k)!/(4k)! = 1/(k binom(4k,k)), k = 1..30",
      all(R(sp.factorial(n-1)*sp.factorial(3*n), sp.factorial(4*n)) == R(1, n*sp.binomial(4*n, n)) for n in range(1, 31)))
check("Lemma 2.1(iv): B(1/2,4) = 32/35 and max_{[0,1]} t(1-t)^3 = 27/256 at t = 1/4",
      sp.simplify(sp.gamma(R(1, 2))*sp.gamma(4)/sp.gamma(R(9, 2))) == R(32, 35)
      and sp.factor(sp.diff(t*(1-t)**3, t)) == sp.factor((1-t)**2*(1-4*t)) and (t*(1-t)**3).subs(t, R(1, 4)) == R(27, 256))
check("Lemma 2.2: sigma_0..sigma_3 (Taylor coefficients k^j, k = 1..12; sigma_{j+1} = u sigma_j')",
      all(sp.series(sig[j], U, 0, 13).removeO().coeff(U, n) == n**j for j in range(4) for n in range(1, 13))
      and all(zero(sig[j+1] - U*sp.diff(sig[j], U)) for j in range(3)))
check("Lemma 2.4: zeta(2) - 2 zeta(2)/4 = zeta(2)/2 = pi^2/12", sp.zeta(2) - 2*sp.zeta(2)/4 == sp.pi**2/12)
mp.mp.dps = 40
check("Lemma 2.4 numerically: int_0^1 log t/(1+t) dt = -pi^2/12",
      abs(mp.quad(lambda z: mp.log(z)/(1+z), [0, 0.001, 0.1, 1]) + mp.pi**2/12) < mp.mpf(10)**-35)
check("Appendix bounds: int_0^1 t^(-1/4) dt = 4/3, int_0^1 t^(-1/4)|log t| dt = 16/9   (= 1/s and 1/s^2 at s = 3/4)",
      1/R(3, 4) == lit(r"\frac{4}{3}") and 1/R(3, 4)**2 == lit(r"\frac{16}{9}")
      and abs(mp.quad(lambda z: -z**(-0.25)*mp.log(z), [0, 0.001, 0.1, 1]) - mp.mpf(16)/9) < mp.mpf(10)**-12)

def run_proof(tag, x, P, Q, s, p0, p1, c, s2, p2, G1a, delta, G21, Delta, V, V3, kappa, logpole, V0, V30, V31):
    """All certificate identities of Sections 3/4, from the typeset data."""
    g = (4*k+a-3)*(4*k+a-2)*(4*k+a-1)*(4*k+a)*s/den
    check(tag + "g(k+1,a) B_{k+1}(a)/B_k(a) = (k+a) s(k+1,a)", zero(g.subs(k, k+1)*ratio - (k+a)*s.subs(k, k+1)))
    p = P*(4*k+a)/den - x*(k+a)*s.subs(k, k+1) + g
    check(tag + "certificate (15)/Step 1: p(k,0) = p0(k)", zero(p.subs(a, 0) - p0))
    check(tag + "certificate (15)/Step 1: d/da p(k,a)|_0 = p1(k) + c/k", zero(sp.diff(p, a).subs(a, 0) - p1 - c/k))
    check(tag + "p0, p1, p2 are polynomials in k of degree 2",
          all(sp.Poly(sp.expand(q), k).degree() == 2 for q in (p0, p1, p2)))
    G1 = sp.cancel(g.subs(k, 1)*x*6/((a+1)*(a+2)*(a+3)*(a+4)))
    check(tag + "G(1,a) = x s(1,a) = typeset value", zero(G1 - x*s.subs(k, 1)) and zero(G1 - G1a))
    check(tag + "delta = + d/da G(1,a)|_0 = typeset value", zero(sp.diff(G1a, a).subs(a, 0) - delta))
    g2 = 4*(4*k-1)*(4*k-2)*(4*k-3)*s2/(3*(3*k-1)*(3*k-2))
    check(tag + "g2(k+1) B_{k+1}(0)/B_k(0) = k s2(k+1)", zero(g2.subs(k, k+1)*ratio.subs(a, 0) - k*s2.subs(k, k+1)))
    check(tag + "certificate (18)/Step 1: 4Q/(3(3k-1)(3k-2)) = p2 + 1/k + x k s2(k+1) - g2", zero(4*Q/(3*(3*k-1)*(3*k-2)) - (p2 + 1/k + x*k*s2.subs(k, k+1) - g2)))
    check(tag + "G2(1) = g2(1) x B_1(0) = x s2(1) = typeset value", zero(g2.subs(k, 1)*x/4 - G21) and zero(x*s2.subs(k, 1) - G21))
    u = x*t*(1-t)**3
    D = 1 - u
    def W(q):
        co = sp.Poly(sp.expand(q), k).all_coeffs()[::-1]
        return sum(cj*sj.subs(U, u) for cj, sj in zip(co, sig))/t
    L = -W(p0) + (1-c)*sp.diff(D, t)/D
    M = W(p2 - p1)
    check(tag + "Delta = D/x, Delta(0) = Delta(1) = 1/x", zero(Delta - D/x) and zero(Delta.subs(t, 0) - 1/x) and zero(Delta.subs(t, 1) - 1/x))
    check(tag + "certificate (23)/(27): L = V' + 4/(t - T)", zero(L - sp.diff(V, t) - logpole))
    check(tag + "V(0) = typeset value (25)/(29)", zero(V.subs(t, 0) - V0))
    check(tag + "certificate (24)/(28): M - (V-V(0))/t = V3' + kappa Delta'/Delta", zero(M - (V-V0)/t - sp.diff(V3, t) - kappa*sp.diff(Delta, t)/Delta))
    check(tag + "V3(0), V3(1) = typeset values (25)/(29)", zero(V3.subs(t, 0) - V30) and zero(V3.subs(t, 1) - V31))
    check(tag + "rational remainder: V3(1) - V3(0) + delta - G2(1) = 0", zero(V31 - V30 + delta - G21))
    return L, M

print("== Section 3 (Theorem 1, T = -1), formulas as typeset")
P1 = lit("415k^2-343k+62"); Q1 = -lit("581k^2-229k-6")/(4*k)
Delta1 = lit("(t+1)(t^3-4t^2+7t-8)")
check("Delta = -8 - t(1-t)^3 = (t+1)(t^3-4t^2+7t-8); no zero on [0,1]",
      sp.expand(Delta1 + 8 + t*(1-t)**3) == 0 and sp.Poly(sp.expand(Delta1), t).count_roots(0, 1) == 0)
V1 = 4*E['NV']/(15*Delta1**2); V31_ = 2*E['N3']/(75*Delta1**2)
run_proof("[T=-1] ", R(-1, 8), P1, Q1, E['s'], E['p0'], E['p1'], E['c'], E['s2'], E['p2'], E['G1a'], E['delta'], E['G21'],
          Delta1, V1, V31_, E['kappa'], 4/(t+1), E['V0'], E['V30'], E['V31'])
check("[T=-1] 1 - c = -356/15, delta - G2(1) = -3339/100, V3(1) - V3(0) = 3339/100, rho = 27/2048",
      1 - E['c'] == -lit(r"\frac{356}{15}") and E['delta'] - E['G21'] == -lit(r"\frac{3339}{100}")
      and E['V31'] - E['V30'] == R(3339, 100) and R(27, 256)/8 == lit(r"\frac{27}{2048}"))
check("[T=-1] (V - V(0))/t has no pole at t = 0", sp.denom(sp.cancel((V1 - E['V0'])/t)).subs(t, 0) != 0)

print("== Section 4 (Theorem 2, general T), formulas as typeset")
w = T*(1-T)**3
DeltaT = lit("(t-T)\\bigl(t^3+(T-3)t^2+(T^2-3T+3)t+(T-1)^3\\bigr)")
check("Delta = T(1-T)^3 - t(1-t)^3 = (t-T)(t^3+(T-3)t^2+(T^2-3T+3)t+(T-1)^3)", sp.expand(DeltaT - (w - t*(1-t)**3)) == 0)
NVT = sum(E['v%d' % j]*t**j for j in range(8)); N3T = sum(E['y%d' % j]*t**j for j in range(8))
VT = -2*T*(T-1)*NVT/(15*DeltaT**2); V3T = -T*(T-1)*N3T/(75*DeltaT**2)
run_proof("[general T] ", 1/w, E['PT'], E['QT'], E['sT'], E['p0T'], E['p1T'], E['cT'], E['s2T'], E['p2T'], E['G1aT'], E['deltaT'],
          E['G21T'], DeltaT, VT, V3T, E['kappaT'], 4/(t-T), E['V0T'], E['V30T'], E['V31T'])
check("256 w - 27 = -(4T-1)^2 (16T^2-40T+27)", sp.expand(256*w - 27 - lit("-(4T-1)^2(16T^2-40T+27)")) == 0)
rr = sorted(float(r) for r in sp.Poly(256*T*(1-T)**3 + 27, T).nroots() if abs(sp.im(r)) < 1e-12)
check("real roots of 256 T(1-T)^3 = -27 are -0.0830..., 1.4203...", len(rr) == 2 and abs(rr[0] + 0.0830) < 1e-4 and abs(rr[1] - 1.4203) < 1e-4)
print("== Section 4 at T = -1 agrees with Section 3")
sub = lambda e: e.subs(T, -1)
pairs = [('PT', P1), ('QT', Q1), ('sT', E['s']), ('p0T', E['p0']), ('p1T', E['p1']), ('cT', E['c']), ('s2T', E['s2']), ('p2T', E['p2']),
         ('G1aT', E['G1a']), ('deltaT', E['delta']), ('G21T', E['G21']), ('kappaT', E['kappa']), ('V0T', E['V0']), ('V30T', E['V30']), ('V31T', E['V31'])]
check("P_T, Q_T, s, p0, p1, c, s2, p2, G(1,a), delta, G2(1), kappa, V(0), V3(0), V3(1) specialise correctly",
      all(zero(sub(E[n]) - e1) for n, e1 in pairs))
check("V, V3, Delta specialise correctly", zero(sub(VT) - V1) and zero(sub(V3T) - V31_) and zero(sub(DeltaT) - Delta1))

print("== Section 5 (specialisations)")
H2, H4, Hk = sp.symbols('H2 H4 Hk')
P21 = lit("77k^2-53k+10")
num2 = -P21*(H4-Hk) + lit(r"\dfrac{187k-59}{4}") + lit(r"\dfrac{3}{2k}")
check("T = 2: w = -2; typeset numerator of (30) = P_2 h + Q_2", w.subs(T, 2) == -2 and zero(num2 - (E['PT']*(H4-Hk) + E['QT']).subs(T, 2)))
S1n = P21*(H2-Hk) - lit(r"\dfrac{209k^2-113k+18}{2k}")
S2n = P21*(2*H4-H2-Hk) + lit("11k-27") + 6/k
check("T = 2: numerator(Sigma_1) + numerator(Sigma_2) = -2 numerator(30)", zero(S1n + S2n + 2*num2))
check("T = 2: 3 Li_2(1/2) = pi^2/4 - (3/2) log^2 2 and -6 Li_2(1/2) = 3 log^2 2 - pi^2/2",
      sp.simplify(3*(sp.pi**2/12 - sp.log(2)**2/2) - (sp.pi**2/4 - R(3, 2)*sp.log(2)**2)) == 0
      and sp.simplify(-6*(sp.pi**2/12 - sp.log(2)**2/2) - (3*sp.log(2)**2 - sp.pi**2/2)) == 0)
T0 = sp.I/sp.sqrt(3); h = sp.Symbol('h', real=True); kp = sp.Symbol('k', positive=True)
En = sp.expand((E['PT']*h + E['QT']).subs(T, T0).subs(k, kp))
A419 = lit("(95k^2-84k+16)").subs(k, kp)*h + lit("-25k+12").subs(k, kp)
Are = lit("(95k^2-59k+6)").subs(k, kp)*h - lit(r"\dfrac{385k^2-209k+18}{4k}").subs(k, kp)
check("T = i/sqrt3: w = 8/9; Im and Re of the numerator as typeset",
      sp.simplify(w.subs(T, T0) - R(8, 9)) == 0 and sp.simplify(sp.im(En) + 4*sp.sqrt(3)/9*A419) == 0 and sp.simplify(sp.re(En) + Are/3) == 0)
mp.mp.dps = 50
Kc = (mp.polygamma(1, mp.mpf(1)/3) - mp.polygamma(1, mp.mpf(2)/3))/9
zz = mp.mpc(0, -mp.sqrt(3))
cl2 = lambda th: mp.clsin(2, th)
ti2 = mp.pi/3*mp.log(mp.sqrt(3)) + cl2(2*mp.pi/3)/2 + cl2(mp.pi/3)/2
check("T = i/sqrt3: Re Li2(-i sqrt3) = Li2(-3)/4; Im Li2(-i sqrt3) = -Ti2(sqrt3) = -(pi/6)log 3 - (5 sqrt3/8)K; Cl2 values",
      abs(mp.polylog(2, zz).real - mp.polylog(2, -3)/4) < 1e-45 and abs(mp.polylog(2, zz).imag + ti2) < 1e-45
      and abs(ti2 - (mp.pi/6*mp.log(3) + 5*mp.sqrt(3)/8*Kc)) < 1e-45
      and abs(cl2(2*mp.pi/3) - mp.sqrt(3)/2*Kc) < 1e-45 and abs(cl2(mp.pi/3) - 3*mp.sqrt(3)/4*Kc) < 1e-45
      and abs(Kc - mp.nsum(lambda n: (1/(3*n+1)**2 - 1/(3*n+2)**2), [0, mp.inf])) < 1e-30)
check("T = i/sqrt3: multipliers: -3 Ti2 * (-9/(4 sqrt3)) * (8/9) = pi log3/sqrt3 + 15K/4;  (3/4)Li2(-3) * (-3)(8/9) = -2 Li2(-3)",
      abs(-3*ti2*(-9/(4*mp.sqrt(3)))*mp.mpf(8)/9 - (mp.pi*mp.log(3)/mp.sqrt(3) + 15*Kc/4)) < 1e-45)
def series(numf, xv, shift, N):
    tot = mp.mpf(0); r = mp.mpf(xv)/4
    for n in range(1, N):
        tot += numf(n)*r/(n*(3*n-1)*(3*n-2))
        r *= mp.mpf((n+1)*(3*n+3)*(3*n+2)*(3*n+1))/((4*n+4)*(4*n+3)*(4*n+2)*(4*n+1))*xv
    return tot/mp.mpf(xv)**shift
Hm = mp.harmonic; hm = lambda n: Hm(4*n-1) - Hm(n-1)
f = lambda e: sp.lambdify((k, H2, H4, Hk), e, 'mpmath')
ev = lambda e: (lambda n: f(e)(mp.mpf(n), Hm(2*n-1), Hm(4*n-1), Hm(n-1)))
check("numerics: (1) = -pi^2/4;  harmonic-free companion = -3 log 2",
      abs(series(ev(P1*(H4-Hk) + Q1), mp.mpf(-1)/8, 0, 120) + mp.pi**2/4) < 1e-45
      and abs(series(ev(P1 + 0*H4), mp.mpf(-1)/8, 0, 120) + 3*mp.log(2)) < 1e-45)
check("numerics: (30) = pi^2/4 - (3/2)log^2 2;  Sigma_1 + Sigma_2 = 3 log^2 2 - pi^2/2",
      abs(series(ev(num2), mp.mpf(-1)/2, 0, 250) - (mp.pi**2/4 - 1.5*mp.log(2)**2)) < 1e-45
      and abs(series(ev(S1n), mp.mpf(-1)/2, 0, 250) + series(ev(S2n), mp.mpf(-1)/2, 0, 250) - (3*mp.log(2)**2 - mp.pi**2/2)) < 1e-45)
check("numerics: (31) = pi log3/sqrt3 + 15K/4;  (32) = -2 Li_2(-3)   [(9/8)^(k-1) normalisation]",
      abs(series(lambda n: (95*n*n-84*n+16)*hm(n) - 25*n + 12, mp.mpf(9)/8, 1, 4000) - (mp.pi*mp.log(3)/mp.sqrt(3) + 15*Kc/4)) < 1e-45
      and abs(series(lambda n: (95*n*n-59*n+6)*hm(n) - mp.mpf(385*n*n-209*n+18)/(4*n), mp.mpf(9)/8, 1, 4000) + 2*mp.polylog(2, -3)) < 1e-45)

print("== Appendix A (second derivation), formulas as typeset")
x = R(-1, 8)
Z = lit("(3a-5)(3a-2)(3a-1)(3a+1)(3a+2)(3a+4)(3a+5)(3a+8)")
dP = -72*E['dPnum']/Z; dL = -162*E['dLnum']/Z
C = lit("t^3-4t^2+7t-8")
cA = -2*E['Anum']/(5*(t+1)**3*C**3); cA2 = -2*E['A2num']/(25*(t+1)**3*C**3)
P2 = lit("249k^2-143k+14"); Lin = lit("186k-80"); d2 = (3*k-1)*(3*k-2)
check("P_2 = (P + 581k^2-229k-6)/4 and P_2/(k(3k-1)(3k-2)) = 7/k + (186k-80)/((3k-1)(3k-2))",
      sp.expand(4*P2 - P1 - (581*k**2-229*k-6)) == 0 and zero(P2/(k*d2) - 7/k - Lin/d2))
quart = (4*k+a)*(4*k+a-1)*(4*k+a-2)*(4*k+a-3)
q = {}
for nm, numr, d in (('P', P1, dP), ('L', Lin, dL)):
    g = d*quart/d2
    qq = sp.cancel(numr/d2 - (g.subs(k, k+1)*x*ratio - g))
    good = not sp.denom(qq).has(k) and sp.Poly(qq, k).degree() == 3
    dens = sp.lcm([sp.denom(sp.cancel(cf)) for cf in sp.Poly(qq, k).all_coeffs()])
    check("(33) for %s: q_%s is a cubic polynomial in k; denominators divide Z(a); Z has no zero in |a| <= 1/4" % (nm, nm),
          good and sp.rem(sp.expand(Z), dens, a) == 0 and all(abs(r) > R(1, 4) for r in sp.solve(Z, a)))
    q[nm] = sp.Poly(qq, k)
u = x*t*(1-t)**3
Qof = lambda qq: sum(cf*sig[j].subs(U, u) for j, cf in enumerate(qq.all_coeffs()[::-1]))/t
cU = sp.cancel(Qof(q['P']).subs(a, 0)); cV = sp.cancel(sp.diff(Qof(q['P']), a).subs(a, 0)); cW = sp.cancel(Qof(q['L']).subs(a, 0))
B1 = 6/((a+1)*(a+2)*(a+3)*(a+4))
check("c_P, c_L = typeset values", sp.diff((dP*quart/d2).subs(k, 1)*x*B1, a).subs(a, 0) == E['cP'] and ((dL*quart/d2).subs(k, 1)*x*B1).subs(a, 0) == E['cL'])
D = 1 - u
check("-8 D = (t+1) C", zero(-8*D - (t+1)*C))
check("(34a) U = A' - 10/(t+1) - 7 C'/C", zero(cU - (sp.diff(cA, t) - 10/(t+1) - 7*sp.diff(C, t)/C)))
check("(34b) D'/D = 1/(t+1) + C'/C", zero(sp.diff(D, t)/D - 1/(t+1) - sp.diff(C, t)/C))
check("(34c) (A - A(0))/t - V - W = A2' - 8 D'/D", zero((cA - cA.subs(t, 0))/t - cV - cW - (sp.diff(cA2, t) - 8*sp.diff(D, t)/D)))
check("A2(1) - A2(0) = 13851/400 = -(c_P + c_L)", cA2.subs(t, 1) - cA2.subs(t, 0) == lit(r"\frac{13851}{400}") and E['cP'] + E['cL'] == -R(13851, 400))

print("paper_check.py:", "ALL PASS -- every certificate formula, as typeset, re-verified" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
