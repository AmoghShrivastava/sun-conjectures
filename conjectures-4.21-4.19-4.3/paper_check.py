#!/usr/bin/env python3
"""
paper_check.py -- guard against transcription errors in paper/sun_harmonic.tex.

Formulas in the LaTeX source that are enclosed between the comment lines
    %%CHECK name
    ...
    %%END
are extracted, converted to sympy expressions by a small TeX-to-expression translator, and the
identities of the paper are then asserted from the formulas EXACTLY AS TYPESET.  Displayed
equalities that are not polynomial/rational identities (integral evaluations, series, values of
dilogarithms) are re-checked numerically by code that mirrors the text; those checks are
labelled "[num]".

Usage:  python3 paper_check.py [path/to/sun_harmonic.tex]
Requires: sympy, mpmath.  Exits nonzero on any failure.
"""
import os
import re
import sys
import sympy as sp
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
TEX = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "paper", "sun_harmonic.tex")
SRC = open(TEX, encoding="utf-8").read()

R = sp.Rational
I = sp.I
r3 = sp.sqrt(3)
w = R(-1, 2) + I*r3/2
k, T, m, t, g, y, G, X, K, J, s, v = sp.symbols('k T m t g y G X K J s v')
C, Hp, Hq, Ha, Hb, Hc, l2, l3, lam, X0, X1, c2, c1 = sp.symbols('C Hp Hq Ha Hb Hc l2 l3 lam X0 X1 c2 c1')
LOC = dict(k=k, T=T, m=m, t=t, g=g, y=y, G=G, X=X, K=K, J=J, s=s, v=v,
           C=C, Hp=Hp, Hq=Hq, Ha=Ha, Hb=Hb, Hc=Hc, l2=l2, l3=l3, lam=lam, X0=X0, X1=X1, c2=c2,
           r3=r3, I=I, w=w, pi=sp.pi)
ok = True
def check(name, cond, info=""):
    global ok
    cond = bool(cond)
    ok &= cond
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""), flush=True)
def zero(e):
    e = sp.together(sp.expand(e))
    return sp.simplify(sp.expand(sp.numer(e))) == 0

# ------------------------------------------------------------------ TeX -> sympy
MACROS = [(r'\binom{4k}{k}', '@C@'), (r'H^{(2)}_{2k}', '@Hq@'), (r'H^{(2)}_{k}', '@Hp@'),
          (r'H_{2k-1}', '@Hb@'), (r'H_{4k-1}', '@Hc@'), (r'H_{k-1}', '@Ha@'),
          (r'\log^{2}2', '(@l2@**2)'), (r'\log 3', '@l3@'), (r'\sqrt{3}', '@r3@'), (r'\ii', '@I@'),
          (r'\omega', '@w@'), (r'\sigma', 's'), (r'\nu', 'v'), (r'\pi', '@pi@'), (r'\lambda', '@lam@'),
          (r'X_{0}', '@X0@'), (r'X_{1}', '@X1@'), (r'c_{2}', '@c2@'), (r'\cdot', '*')]
JUNK = [r'\Bigl', r'\Bigr', r'\bigl', r'\bigr', r'\left', r'\right', r'\,', r'\notag', r'\qquad', '\\\\', '&']
def _group(s_, i):
    assert s_[i] == '{', (s_, i)
    depth = 0
    for j in range(i, len(s_)):
        if s_[j] == '{': depth += 1
        elif s_[j] == '}':
            depth -= 1
            if depth == 0:
                return s_[i+1:j], j+1
    raise ValueError("unbalanced braces: " + s_)
def _fracs(s_):
    while True:
        mm = re.search(r'\\[dt]?frac', s_)
        if not mm: return s_
        num, j = _group(s_, mm.end()); den, j2 = _group(s_, j)
        s_ = s_[:mm.start()] + "((" + num + ")/(" + den + "))" + s_[j2:]
def tex2sympy(src):
    s_ = src
    for a, b in MACROS: s_ = s_.replace(a, b)
    for a in JUNK: s_ = s_.replace(a, '')
    s_ = re.sub(r'\s+', '', s_)
    s_ = _fracs(s_)
    s_ = re.sub(r'\^\{([^{}]*)\}', r'**(\1)', s_)
    s_ = re.sub(r'\^([0-9A-Za-z])', r'**\1', s_)
    assert '\\' not in s_ and '{' not in s_ and '}' not in s_, "untranslated TeX: " + s_
    toks = re.findall(r'@\w+@|\d+|\*\*|[A-Za-z]|[-+*/()]', s_)
    assert ''.join(toks) == s_, "untokenisable: " + s_
    out = []
    for tk in toks:
        atom = tk.isdigit() or tk.isalpha() or tk.startswith('@')
        if out:
            prev = out[-1]
            left = prev.isdigit() or prev.isalnum() or prev == ')'
            if left and (atom or tk == '('): out.append('*')
        if tk.startswith('@'): tk = tk.strip('@')
        if tk.isalpha() or (tk.isalnum() and not tk.isdigit()):
            assert tk in LOC, "unknown symbol %r in %r" % (tk, src)
        out.append(tk)
    return sp.sympify(''.join(out), locals=LOC, rational=True)

FR = {mm.group(1): mm.group(2) for mm in re.finditer(r'^%%CHECK (\w+)\n(.*?)\n%%END', SRC, re.S | re.M)}
print("extracted %d marked formulas from %s" % (len(FR), os.path.relpath(TEX, HERE)))
E = {name: tex2sympy(body) for name, body in FR.items()}
expected = ("s423 v423 s424 v424 s421 v421 s422 v422 s48 v48 PT QT s425 v425 rho0 rho1 e0 e1 e3 alphaT sA vSA "
            "alphaA omzA splitA yA dm1A dm2A rA hA1 hA2 UA dUA modU reUA ybrA pB qB alphaB ImE ImLam ZB uB kappaB ImY "
            "b0B b1B b3B br421 br422 rat422 pf2C pf1C FC tauC dtauC cubC oneFC wC VC").split()
check("all %d expected marked formulas are present, and no others" % len(expected), sorted(expected) == sorted(FR))
def lit(texstr):
    """A formula displayed outside the markers: it must literally occur in the source."""
    global ok
    if texstr not in SRC:
        ok = False
        print("FAIL  literal not found in the TeX source: " + texstr)
    return tex2sympy(texstr)

mp.mp.dps = 32
TOL = mp.mpf(10)**-24
def small(x): return abs(x) < TOL
Li = lambda z_: mp.polylog(2, z_)
Kn = (mp.zeta(2, mp.mpf(1)/3) - mp.zeta(2, mp.mpf(2)/3))/9
VALS = {l2: mp.log(2), l3: mp.log(3), K: Kn, sp.pi: mp.pi}
def num(e):
    return mp.mpmathify(sp.N(e.subs({l2: sp.log(2), l3: sp.log(3), K: sp.Float(str(Kn), 40)}), 34))

# ------------------------------------------------------------------ Section 1: statements (numerics)
print("== Section 1 (statements, as typeset; numerical confirmation)")
def series(expr, base, N, k0=1):
    """sum_{k=k0}^{N} of the typeset summand; harmonic numbers generated exactly as defined."""
    f = sp.lambdify((k, C, Ha, Hb, Hc, Hp, Hq), expr, 'mpmath')
    tot = mp.mpf(0); last = None
    for kk in range(k0, N+1):
        h = lambda n: mp.harmonic(n) if n > 0 else mp.mpf(0)
        h2 = lambda n: mp.zeta(2) - mp.zeta(2, n+1) if n > 0 else mp.mpf(0)
        last = f(mp.mpf(kk), mp.binomial(4*kk, kk), h(kk-1), h(2*kk-1), h(4*kk-1), h2(kk), h2(2*kk))
        tot += last
    return tot, last
LBL = {"423": "(1.1) [Sun (4.23)]", "424": "(1.2) [Sun (4.24)]", "421": "(1.3) [Sun (4.21)]", "422": "(1.4) [Sun (4.22)]", "48": "(1.5) [Sun (4.8)]", "425": "(1.9) [Sun (4.25)]"}
for nm, N, k0, rate in (("423", 50, 1, "27/512"), ("424", 50, 1, "27/512"), ("421", 1700, 1, "243/256"),
                        ("422", 1700, 1, "243/256"), ("48", 220, 0, "16/27"), ("425", 40, 1, "27/2048")):
    S, last = series(E['s'+nm], None, N, k0)
    val = num(E['v'+nm])
    check("[num] %s: series - typeset value  (N = %d terms, ratio %s)" % (LBL[nm], N, rate), small(S - val),
          "diff %s, last term %s" % (mp.nstr(S - val, 3), mp.nstr(last, 3)))
S, last = series(E['sA'], None, 50)
check("[num] (3.3): S_A = 3 Li_2(1/2) = typeset value", small(S - 3*Li(mp.mpf(1)/2)) and small(S - num(E['vSA'])))
check("[num] K = L(2,(./3)) = 0.7813024128...; g_0 = 0.2955977425...; nu = 0.5436890126... as printed",
      abs(Kn - mp.mpf('0.7813024128')) < 1e-10 and abs(mp.findroot(lambda z_: z_**3+z_**2+3*z_-1, 0.3) - mp.mpf('0.2955977425')) < 1e-10
      and abs(mp.findroot(lambda z_: z_**3+z_**2+z_-1, 0.5) - mp.mpf('0.5436890126')) < 1e-10
      and all(sv in SRC for sv in ('0.7813024128', '0.2955977425', '0.5436890126')))

# ------------------------------------------------------------------ Section 2
print("== Section 2 (preliminaries)")
d = (3*k-1)*(3*k-2)
mu = m**3*(1-m)
rho = [E['rho0'], E['rho1'], R(4, 3), sp.Integer(1)]
e = [E['e0'], E['e1'], sp.Integer(0), E['e3']]
Bs = lambda p_, q_: sp.gamma(p_)*sp.gamma(q_)/sp.gamma(p_+q_)
Bf = lambda p_, q_: R(sp.factorial(p_-1)*sp.factorial(q_-1), sp.factorial(p_+q_-1))
check("Lemma 2.1: B(3k-2+j,k) = rho_j(k) B_k (j = 0..3), symbolic and exact for k = 1..12",
      all(sp.simplify(sp.gammasimp(Bs(3*k-2+j, k)/Bs(k, 3*k+1)) - rho[j]) == 0 for j in range(4))
      and all(Bf(3*n-2+j, n) == rho[j].subs(k, n)*Bf(n, 3*n+1) for n in range(1, 13) for j in range(4)))
check("B_k = (k-1)!(3k)!/(4k)! = 1/(k binom(4k,k)), k = 1..30;  max mu = mu(3/4) = 27/256",
      all(R(sp.factorial(n-1)*sp.factorial(3*n), sp.factorial(4*n)) == R(1, n*sp.binomial(4*n, n)) for n in range(1, 31))
      and sp.factor(sp.diff(mu, m)) == sp.factor(m**2*(3-4*m)) and mu.subs(m, R(3, 4)) == R(27, 256))
check("Lemma 2.1: H_{4k-3+j} = H_{4k-1} - e_j(k), k = 1..8",
      all(sp.harmonic(4*n-3+j) == sp.harmonic(4*n-1) - e[j].subs(k, n) for n in range(1, 9) for j in range(4)))
al_test = [R(2, 3), -1, R(5, 7), 3]
for n in (1, 3):
    lhs = mp.quad(lambda z_: sum(float(al_test[j])*z_**j for j in range(4))*(z_**3*(1-z_))**(n-1)*mp.log(1-z_), [0, 0.5, 1])
    Bn = mp.beta(n, 3*n+1)
    rhs = -Bn*((mp.harmonic(4*n-1)-mp.harmonic(n-1))*sum(al_test[j]*rho[j].subs(k, n) for j in range(4))
               - sum(al_test[j]*e[j].subs(k, n)*rho[j].subs(k, n) for j in range(4)))
    check("[num] Lemma 2.1, eq. (2.2) at k = %d for a test cubic" % n, abs(lhs - mp.mpmathify(rhs)) < mp.mpf(10)**-14)
for a_ in (mp.mpc(2, 0), mp.mpc(-0.3, 0.4), mp.mpc(0.6, -0.2), mp.mpc(-1, 0)):
    check("[num] (D1) at a = %s" % mp.nstr(a_, 3),
          small(mp.quad(lambda z_: mp.log(z_)/(z_-a_), [0, 0.5, 1]) - Li(1/a_))
          and small(mp.quad(lambda z_: mp.log(1-z_)/(z_-a_), [0, 0.5, 1]) + Li(1/(1-a_))))
Lr = lambda z_: Li(z_) + mp.log(z_)*mp.log(1-z_)/2
Dbw = lambda z_: mp.im(Li(z_)) + mp.arg(1-z_)*mp.log(abs(z_))
check("[num] (D2): Li2(1/2); duplication; Landen", small(Li(0.5) - (mp.pi**2/12 - mp.log(2)**2/2))
      and small(Li(mp.mpf('0.49')) - 2*Li(mp.mpf('0.7')) - 2*Li(-mp.mpf('0.7')))
      and small(Li(-mp.mpf('1.7')) + Li(mp.mpf('1.7')/mp.mpf('2.7')) + mp.log(mp.mpf('2.7'))**2/2))
xx, yy = mp.mpf('0.31'), mp.mpf('0.77')
check("[num] (D3): reflection and five-term relation (2.3) for Rogers' L",
      small(Lr(xx) + Lr(1-xx) - mp.pi**2/6) and small(Lr(xx) + Lr(yy) - Lr(xx*yy) - Lr(xx*(1-yy)/(1-xx*yy)) - Lr(yy*(1-xx)/(1-xx*yy))))
xc, yc = mp.mpc('0.3', '0.8'), mp.mpc('-1.2', '0.45')
check("[num] (D4): symmetries of D and five-term relation (2.5)",
      small(Dbw(mp.conj(xc)) + Dbw(xc)) and small(Dbw(1-xc) + Dbw(xc)) and small(Dbw(1/xc) + Dbw(xc))
      and small(Dbw(xc/(xc-1)) + Dbw(xc)) and small(Dbw(1/(1-xc)) - Dbw(xc))
      and small(Dbw(xc) + Dbw(yc) + Dbw((1-xc)/(1-xc*yc)) + Dbw(1-xc*yc) + Dbw((1-yc)/(1-xc*yc))))
Cl = lambda th: mp.clsin(2, th)
c1n, c2n = Cl(mp.pi/3), Cl(2*mp.pi/3)
check("[num] (D5): D(e^{i th}) = Cl2(th); int_0^phi log(2 sin) = -Cl2(2 phi)/2; duplication; (2.6)",
      small(Dbw(mp.expj(mp.mpf('1.1'))) - Cl(mp.mpf('1.1')))
      and small(mp.quad(lambda z_: mp.log(2*mp.sin(z_)), [0, 1, 2]) + Cl(4)/2)
      and small(Cl(mp.mpf('1.4')) - 2*Cl(mp.mpf('0.7')) + 2*Cl(mp.pi - mp.mpf('0.7')))
      and small(c2n - mp.sqrt(3)/2*Kn) and small(c1n - 1.5*c2n) and small(c1n - 3*mp.sqrt(3)/4*Kn))
check("[num] (2.7): A(-y^2) = arctan(y)/y, A(y^2) = artanh(y)/y",
      small(mp.nsum(lambda n: (-mp.mpf('0.09'))**n/(2*n+1), [0, mp.inf]) - mp.atan(mp.mpf('0.3'))/mp.mpf('0.3'))
      and small(mp.nsum(lambda n: mp.mpf('0.09')**n/(2*n+1), [0, mp.inf]) - mp.atanh(mp.mpf('0.3'))/mp.mpf('0.3')))

# ------------------------------------------------------------------ Section 3
print("== Section 3 (the family)")
PT, QT, alT = E['PT'], E['QT'], E['alphaT']
cT = T*(1-T)**3
check("(3.1): alpha_T(m) (m - (1-T)) = 3 (c - mu)", sp.expand(alT*(m-(1-T)) - 3*(cT-mu)) == 0)
alTj = [sp.Poly(sp.expand(alT), m).coeff_monomial(m**j) for j in range(4)]
check("(3.2): sum_j alpha_{T,j} rho_j = P_T/d   (T, k symbolic)", zero(sum(alTj[j]*rho[j] for j in range(4)) - PT/d))
check("(3.2): sum_j alpha_{T,j} e_j rho_j = -Q_T/d   (T, k symbolic)", zero(sum(alTj[j]*e[j]*rho[j] for j in range(4)) + QT/d))
fam = lambda Tv: (PT.subs(T, Tv)*(Hc-Ha) + QT.subs(T, Tv))/(k*d*C*(Tv*(1-Tv)**3)**k)
check("T = 2: c = -2, P_2, Q_2 as printed; summand of (3.3) = family summand",
      cT.subs(T, 2) == -2 and sp.expand(PT.subs(T, 2) + lit("77k^2-53k+10")) == 0
      and zero(QT.subs(T, 2) - lit(r"\frac{187k-59}{4}+\frac{3}{2k}")) and zero(E['sA'] - fam(2)))
check("T = -1: c = -8, P_{-1}, Q_{-1} as printed; summand of (1.9) = family summand; 3 Li2(-1) = -pi^2/4 = typeset value",
      cT.subs(T, -1) == -8 and sp.expand(PT.subs(T, -1) - lit("415k^2-343k+62")) == 0
      and zero(QT.subs(T, -1) - lit(r"-\frac{581k^2-229k-6}{4k}")) and zero(E['s425'] - fam(-1))
      and small(3*Li(-1) - num(E['v425'])))
def fam_num(Tv, N=None):
    c_ = Tv*(1-Tv)**3
    f = sp.lambdify((k, T), PT, 'mpmath'); q_ = sp.lambdify((k, T), QT, 'mpmath')
    tot = 0; kk = 1
    while True:
        term = (f(kk, Tv)*(mp.harmonic(4*kk-1)-mp.harmonic(kk-1)) + q_(kk, Tv))/(kk*(3*kk-1)*(3*kk-2)*mp.binomial(4*kk, kk)*c_**kk)
        tot += term; kk += 1
        if abs(term) < mp.mpf(10)**-30 and kk > 8: return tot
for Tv in (mp.mpf(3), mp.mpc('0.5', '0.6'), mp.mpc(-2, 3), mp.mpf('-0.2')):
    check("[num] Theorem 1.1 at T = %s" % mp.nstr(Tv, 3), small(fam_num(Tv) - 3*Li(1/Tv)))

# ------------------------------------------------------------------ Section 4
print("== Section 4 (Theorem A)")
P = lit("77k^2-53k+10")
alA = E['alphaA']
check("alpha = alpha_T at T = 2;  1 - z = (2+mu)/2 = typeset factorisation;  3(1-z)/(1+m) = x alpha",
      sp.expand(alA - alT.subs(T, 2)) == 0 and sp.expand(E['omzA'] - (2+mu)/2) == 0
      and zero(3*E['omzA']/(1+m) - R(-1, 2)*alA))
alAj = [sp.Poly(alA, m).coeff_monomial(m**j) for j in range(4)]
check("(4.1): sum_j alpha_j rho_j = -P(k)/d(k)", zero(sum(alAj[j]*rho[j] for j in range(4)) + P/d))
check("(4.2): (209k^2-113k+18)/(2k d) = typeset split;  (64k-16)/d = 18 rho_0 - 24 rho_1",
      zero(lit("209k^2-113k+18")/(2*k*d) - E['splitA']) and zero(lit("64k-16")/d - (18*rho[0]-24*rho[1])))
hs = [sp.harmonic(2*n-1) - sp.harmonic(n-1) for n in range(1, 9)]
check("h_1 - h_0 = 1, h_{n+1} - h_n = 1/(2n+1) - 1/(2n), 0 <= h_k <= 1  (k <= 8)",
      hs[0] == 1 and all(hs[n] - hs[n-1] == R(1, 2*n+1) - R(1, 2*n) for n in range(1, 8)) and all(0 <= h_ <= 1 for h_ in hs))
ms = 1/(1+2*t**2)
yA = E['yA']
check("(4.6): mu/2 = y^2; dm/(1+m); dm/(1-m)  under m = 1/(1+2t^2)",
      zero(mu.subs(m, ms)/2 - yA**2) and zero(sp.diff(ms, t)/(1+ms) + E['dm1A']) and zero(sp.diff(ms, t)/(1-ms) + E['dm2A']))
thp = sp.diff(yA, t)/(1+yA**2)
check("(4.7): r(t) as typeset (m = 1/(1+2t^2)) = (24m-18)/(2+mu) * (-dm/dt) = 12 t theta'",
      zero(E['rA'].subs(m, ms) - 12*t*thp) and zero(E['rA'].subs(m, ms) - ((24*m-18)/(2+mu)).subs(m, ms)*(-sp.diff(ms, t))))
check("Y_1 weight: (1/y) * 2t/((1+2t^2)(1+t^2)) = 2 (1+2t^2)/(1+t^2)", zero(E['dm1A']/yA - 2*(1+2*t**2)/(1+t**2)))
check("(4.9): the two typeset forms of h agree, and h = -(3/2)*[2t/((1+2t^2)(1+t^2))] + (9/2)*[2/(t(1+2t^2))]",
      zero(E['hA1'] - E['hA2']) and zero(E['hA1'] - (-R(3, 2)*E['dm1A'] + R(9, 2)*E['dm2A'])))
U = E['UA']
check("(4.10): 1 + i y = (1 + i t)(1 - U);  (1+it)(1+4t^2-4it^3) = (1+2t^2)^2 + it",
      zero(1 + I*yA - (1+I*t)*(1-U)) and sp.expand((1+I*t)*(1+4*t**2-4*I*t**3) - (1+2*t**2)**2 - I*t) == 0)
ReU = E['reUA']
check("(4.11): U'/U as typeset; Re U'/U = h/3 = typeset bracket; Im U'/U = -1/(1+t^2) = (1+2t^2)/(1+t^2) - 2",
      zero(sp.diff(U, t)/U - E['dUA']) and zero(E['dUA'] - (ReU - I/(1+t**2))) and zero(ReU - E['hA1']/3)
      and zero(-1/(1+t**2) - ((1+2*t**2)/(1+t**2) - 2)))
check("(4.12): (1+2t^2)^4 - 16 t^6 (t^2+1) = typeset polynomial (so |U| < 1)",
      sp.expand((1+2*t**2)**4 - 16*t**6*(t**2+1) - E['modU']) == 0)
check("L' = i y'/(1+iy) = ell'/2 + i theta'", zero(I*sp.diff(yA, t)/(1+I*yA) - (sp.diff(sp.log(1+yA**2), t)/2 + I*thp)))
check("typeset bracket in y: 3/y + 1/(1+y) - 4/(y+1/2) = 3[1/y - 1/(y+1)] - 4[1/(y+1/2) - 1/(y+1)];  y = t^2 change of variable",
      zero(E['ybrA'] - (3*(1/y-1/(y+1)) - 4*(1/(y+R(1, 2)) - 1/(y+1))))
      and zero(ReU - (2*t*E['ybrA'].subs(y, t**2)/2)))
check("final arithmetic: 3 pi^2/6 - 4(pi^2/12 - log^2 2/2) = pi^2/6 + 2 log^2 2;  -pi^2 + 6[(1/4)(pi^2/6 + 2 l^2) + pi^2/8] = 3 l^2",
      sp.expand(3*sp.pi**2/6 - 4*(sp.pi**2/12 - l2**2/2) - (sp.pi**2/6 + 2*l2**2)) == 0
      and sp.expand(-sp.pi**2 + 6*(R(1, 4)*(sp.pi**2/6 + 2*l2**2) + sp.pi**2/8) - E['v423']) == 0)
num_of = lambda e_: sp.numer(sp.together(e_))
N423 = sp.expand(E['s423']*k*d*(-2)**k*C); N424 = sp.expand(E['s424']*k*d*(-2)**k*C); NSA = sp.expand(E['sA']*k*d*(-2)**k*C)
check("Section 4.6: N_(1.1) + N_(1.2) = 2P(H_{4k-1}-H_{k-1}) - (187k-59)/2 - 3/k = -2 N_(3.3);  -2 S_A - 3 log^2 2 = -pi^2/2",
      zero(N423 + N424 + 2*NSA) and zero(N423 + N424 - (2*P*(Hc-Ha) - lit(r"\frac{187k-59}{2}") - 3/k))
      and sp.expand(-2*E['vSA'] - E['v423'] - E['v424']) == 0)
# numerics for Section 4
yf = lambda s_: s_/(1+2*s_*s_)**2
th = lambda s_: mp.atan(yf(s_)); el = lambda s_: mp.log(1+yf(s_)**2)
pts = [0, mp.mpf(1)/4, 1, 4, 30, mp.inf]
xq = mp.mpf(-1)/2
zf = lambda mm: -mm**3*(1-mm)/2
bn = lambda n: mp.quad(lambda mm: zf(mm)**n/(1+mm), [0, mp.mpf(3)/4, 1])
tk = lambda kk: xq**kk/(kk*(3*kk-1)*(3*kk-2)*mp.binomial(4*kk, kk))
check("[num] (4.1): 3(b_{k-1} - b_k) = -P(k) t_k, k = 1..4;  (4.3): x^k B_k = int z^k/(1-m)",
      all(small(3*(bn(n-1)-bn(n)) + (77*n*n-53*n+10)*tk(n)) for n in range(1, 5))
      and small(xq**2*mp.beta(2, 7) - mp.quad(lambda mm: zf(mm)**2/(1-mm), [0, 0.5, 1])))
Y1 = sum(bn(n)/(2*n+1) for n in range(0, 22)); Lam0 = sum(bn(n)/n for n in range(1, 22))
L0 = sum(xq**n*mp.beta(n, 3*n+1)/n for n in range(1, 40)); R1 = sum((64*n-16)*tk(n) for n in range(1, 40))
S423n, _ = series(E['s423'], None, 40)
check("[num] (4.4): LHS(1.1) = -3 Y_1 + (3/2) Lambda_0 - (9/2) L_0 - R_1", small(S423n - (-3*Y1 + 1.5*Lam0 - 4.5*L0 - R1)))
rAf = sp.lambdify(t, E['rA'].subs(m, ms), 'mpmath')
check("[num] t-integrals for Y_1, Lambda_0, L_0, R_1",
      small(Y1 - 2*mp.quad(lambda s_: th(s_)*(1+2*s_*s_)/(1+s_*s_), pts))
      and small(Lam0 + mp.quad(lambda s_: el(s_)*2*s_/((1+2*s_*s_)*(1+s_*s_)), pts))
      and small(L0 + mp.quad(lambda s_: el(s_)*2/(s_*(1+2*s_*s_)), pts))
      and small(R1 - mp.quad(rAf, pts)))
hAf = sp.lambdify(t, E['hA2'], 'mpmath')
Gf = lambda s_: -6*th(s_)*(1+2*s_*s_)/(1+s_*s_) + el(s_)*hAf(s_) - rAf(s_)
check("[num] (4.8): int_0^inf G = LHS(1.1) = 3 log^2 2", small(mp.quad(Gf, pts) - S423n) and small(S423n - 3*mp.log(2)**2))
Uf = sp.lambdify(t, U, 'mpmath')
prim = lambda s_: -6*Li(Uf(s_)) + 12j*s_*mp.log(1+1j*yf(s_))
reUf = sp.lambdify(t, ReU, 'mpmath')
remf = lambda s_: 6*(0.5*mp.log(1+s_*s_)*reUf(s_) + mp.atan(s_)/(1+s_*s_))
aa, bb = mp.mpf('0.2'), mp.mpf(3)
check("[num] (4.14),(4.15): Log(1-U) = L - Log(1+it); int_a^b G = Re[prim]_a^b + int_a^b remainder  (a = 0.2, b = 3)",
      all(small(mp.log(1-Uf(s_)) - (mp.log(1+1j*yf(s_)) - mp.log(1+1j*s_))) for s_ in (mp.mpf('0.01'), mp.mpf(1), mp.mpf(50)))
      and small(mp.quad(Gf, [aa, 1, bb]) - mp.re(prim(bb) - prim(aa)) - mp.quad(remf, [aa, 1, bb])))
check("[num] boundary values: Re prim(0+) = 0, Re prim(inf) = -pi^2", abs(mp.re(prim(mp.mpf(10)**-12))) < 1e-10
      and abs(mp.re(prim(mp.mpf(10)**12)) + mp.pi**2) < 1e-10)
Hcal = lambda b_: mp.quad(lambda z_: mp.log(1+z_)*(1/(z_+b_) - 1/(z_+1)), [0, 1, 10, mp.inf])
check("[num] int arctan t/(1+t^2) = pi^2/8;  H(b) = Li2(1-b) at b = 0, 1/2, 0.3;  (4.16) remainder integral = pi^2 + 3 log^2 2",
      small(mp.quad(lambda s_: mp.atan(s_)/(1+s_*s_), [0, 1, mp.inf]) - mp.pi**2/8)
      and small(Hcal(0) - mp.pi**2/6) and small(Hcal(mp.mpf(1)/2) - Li(mp.mpf(1)/2)) and small(Hcal(mp.mpf('0.3')) - Li(mp.mpf('0.7')))
      and small(mp.quad(remf, pts) - (mp.pi**2 + 3*mp.log(2)**2)))
T32 = mp.mpf(3)/2
P32 = lit("-15k^2+12k-3")
rem32 = sum((sp.lambdify(k, P32, 'mpmath')(n)*(2*mp.harmonic(4*n-1)-mp.harmonic(2*n-1)-mp.harmonic(n-1)) + 6 - 6*n)
            / (n*(3*n-1)*(3*n-2)*mp.binomial(4*n, n)*(-mp.mpf(3)/16)**n) for n in range(1, 140))
check("[num] Remark 4.1 (unproved observation): P_{3/2} as printed, c = -3/16, and the numerical agreement (series ratio 9/16, 139 terms)",
      sp.expand(PT.subs(T, R(3, 2)) - P32) == 0 and cT.subs(T, R(3, 2)) == R(-3, 16)
      and small(rem32 - (7*mp.pi**2 + 24*mp.log(2)*mp.log(3) - 21*mp.log(3)**2 - 24*Li(mp.mpf(1)/3))/6)
      and small(rem32 - (7*mp.pi**2/6 + 4*mp.log(2)*mp.log(3) - mp.mpf(7)/2*mp.log(3)**2 - 4*Li(mp.mpf(1)/3))))

# ------------------------------------------------------------------ Section 5
print("== Section 5 (Theorem B)")
PB = lit("13k^2-15k+2")
p_, q_ = E['pB'], E['qB']
Phi = m**2 + p_*m + q_
Phib = m**2 + sp.conjugate(p_)*m + sp.conjugate(q_)
check("(5.1): 1 - 9 mu = 9m^4 - 9m^3 + 1 = 9 Phi conj(Phi); Im Phi = (1-m)/(2 sqrt3); Phi(0) = omega/3, Phi(1) = 1/3",
      sp.expand(1 - 9*mu - lit("9m^4-9m^3+1")) == 0 and zero(9*Phi*Phib - (1-9*mu))
      and zero((Phi-Phib)/(2*I) - (1-m)/(2*r3)) and zero(Phi.subs(m, 0) - w/3) and zero(Phi.subs(m, 1) - R(1, 3)))
alB = E['alphaB']
check("alpha = 3 Phi' conj(Phi) = typeset cubic", zero(3*sp.diff(Phi, m)*Phib - alB))
alBj = [sp.Poly(sp.expand(alB), m).coeff_monomial(m**j) for j in range(4)]
check("(5.3): sum_j alpha_j rho_j = -(2i/(3 sqrt3)) P/d", zero(sum(alBj[j]*rho[j] for j in range(4)) + 2*I/(3*r3)*PB/d))
kr = sp.Symbol('kr', real=True)
EB = sp.expand(sp.together(sum(alBj[j]*e[j]*rho[j] for j in range(4)).subs(k, kr)))
check("(5.3): Im sum_j alpha_j e_j rho_j = typeset (12-4k)/(3 sqrt3 d)", zero(sp.im(EB) - E['ImE'].subs(k, kr)))
check("(4k-1)/d = (18 rho_0 - 24 rho_1)/16;  (9/16)*(18-24m) = (27/8)(3-4m);  (27/8)(2/3) = 9/4",
      zero((4*k-1)/d - (18*rho[0]-24*rho[1])/16) and sp.expand(R(9, 16)*(18-24*m) - R(27, 8)*(3-4*m)) == 0 and R(27, 8)*R(2, 3) == R(9, 4))
msig = 1/(1+s**2)
Z = E['ZB']; u = E['uB']; um = u.subs(s, -s)
sr = sp.Symbol('sr', real=True)
check("sqrt z = Z: Z^2 = 9 mu(m(sigma))", zero(Z**2 - 9*mu.subs(m, msig)))
check("(5.12): 1+Z, 1-Z, conj(u) = 1 - u^-, Phi(m) = -omega u u^-/(1+sigma^2)^2",
      zero(1+Z - 3*(1-u)*um/(1+s**2)**2) and zero(1-Z - 3*(1-um)*u/(1+s**2)**2)
      and zero(sp.conjugate(u.subs(s, sr)) - (1-um.subs(s, sr))) and zero(Phi.subs(m, msig) + w*u*um/(1+s**2)**2))
check("(5.13): (1/Z) dlog Phi/dsigma = u'/u - (u^-)'/u^- + kappa, kappa as typeset",
      zero(sp.diff(Phi.subs(m, msig), s)/Phi.subs(m, msig)/Z - (sp.diff(u, s)/u - sp.diff(um, s)/um + E['kappaB'])))
check("(5.14): u(0) = 1/(1-omega);  sigma dZ/dsigma = -(3/2)(4m-3) dm/dsigma",
      zero(u.subs(s, 0) - 1/(1-w)) and zero(s*sp.diff(Z, s) + R(3, 2)*(4*msig-3)*sp.diff(msig, s)))
numu = sp.expand(u*I*r3)
check("Lemma 5.1: numerator of u has Im = sqrt3(1/2 - sigma), Re = sigma^2 - 1/2; at sigma = 1/2 the real part is -1/4",
      zero(sp.im(numu.subs(s, sr)) - r3*(R(1, 2)-sr)) and zero(sp.re(numu.subs(s, sr)) - (sr**2 - R(1, 2))) and R(1, 4) - R(1, 2) == -R(1, 4))
b0 = E['b0B']
check("(5.18): (X-1)^2 Phi(X/(X-1)) = (1/3)(X^2 + b_0 X + omega);  Im(-b_0) = sqrt3/2",
      zero((X-1)**2*Phi.subs(m, X/(X-1)) - (X**2 + b0*X + w)/3) and zero(sp.im(-b0) - r3/2))
def step(b_, Pi_): return (sp.simplify(-(2+b_)/(1-Pi_)), sp.simplify((1+b_+Pi_)/(1-Pi_)**2))
orbit = [(b0, w)]
for _ in range(4): orbit.append(step(*orbit[-1]))
target = [(b0, w), (E['b1B'], -w**2), (w, -w), (E['b3B'], w**2), (p_, q_)]
check("(5.21)-(5.22): orbit of (b, Pi) as typeset, ending at (p, q); 1 - Pi != 0 at each step; 1 + w^2 = -w, 1 + w = -w^2",
      all(zero(a_[0]-b_[0]) and zero(a_[1]-b_[1]) for a_, b_ in zip(orbit, target))
      and all(sp.simplify(1 - o[1]) != 0 for o in orbit[:4]) and zero(1+w**2+w))
ImLam, ImY = E['ImLam'], E['ImY']
logPhi = X1 + lam/3 + c2/2
check("(5.10)-(5.11): 4 lam/3 - 2<log|Phi|> = typeset Im Lambda_0", sp.expand(4*lam/3 - 2*logPhi - ImLam) == 0)
check("(5.16): -2 c_2 - <log|Phi|> + 2 X_0 + (2/sqrt3) J = typeset Im Y_1", sp.expand(-2*c2 - logPhi + 2*X0 + 2/r3*J - ImY) == 0)
check("assembly for (1.3): 9 Im Y_1 - (15/2) Im Lambda_0 = typeset bracket; J cancels: -(3 sqrt3/2)(6 sqrt3) + 27 = 0",
      sp.expand(9*ImY - R(15, 2)*ImLam - E['br421']) == 0 and sp.expand(-(3*r3/2)*6*r3 + 27) == 0)
dil = {X0: (4*lam/3 - 4*c1/3 - X1)/3}
tot421 = sp.expand((-(3*r3/2)*E['br421'] + 27*J).subs(dil).subs(c2, 2*c1/3))
check("assembly for (1.3): result 27 sqrt3 c_1 = (243/4) K, and /9 = typeset value 27K/4",
      sp.expand(tot421 - 27*r3*c1) == 0 and sp.expand(tot421.subs(c1, 3*r3/4*K) - R(243, 4)*K) == 0
      and sp.expand(tot421.subs(c1, 3*r3/4*K)/9 - E['v421']) == 0)
check("assembly for (1.4): -24 X_1 - 27 Im Y_1 + (21/2) Im Lambda_0 = typeset bracket",
      sp.expand(-24*X1 - 27*ImY + R(21, 2)*ImLam - E['br422']) == 0)
check("assembly for (1.4): -(3 sqrt3/2)(-18 sqrt3) J = 81 J = 36 (9/4) J;  12 sqrt3 Im E_k = 4(12-4k) s_k;  typeset polynomial vanishes",
      sp.expand(-(3*r3/2)*(-18*r3) - 81) == 0 and 36*R(9, 4) == 81 and zero(12*r3*E['ImE']*d - 4*(12-4*k)) and sp.expand(E['rat422']) == 0)
tot422 = sp.expand((-(3*r3/2)*E['br422'].subs(J, 0)).subs(dil).subs(c2, 2*c1/3))
check("assembly for (1.4): bracket = 62 c_1 - 8 lam; result 12 sqrt3 pi log 3 - (837/4) K; /9 = typeset value",
      sp.expand(tot422 + (3*r3/2)*(62*c1 - 8*lam)) == 0
      and sp.expand(tot422.subs(c1, 3*r3/4*K) - (12*r3*lam - R(837, 4)*K)) == 0
      and sp.simplify((tot422.subs(c1, 3*r3/4*K)/9).subs(lam, sp.pi*l3) - E['v422']) == 0)
check("8H_{4k-1}-9H_{2k-1} = 8(H_{4k-1}-H_{k-1}) - 9(H_{2k-1}-H_{k-1}) - H_{k-1};  3H_{2k-1}-4H_{k-1} = 3(H_{2k-1}-H_{k-1}) - H_{k-1}",
      sp.expand(8*Hc-9*Hb - (8*(Hc-Ha) - 9*(Hb-Ha) - Ha)) == 0 and sp.expand(3*Hb-4*Ha - (3*(Hb-Ha) - Ha)) == 0)
# numerics for Section 5
pn = mp.mpmathify(sp.N(p_, 40)); qn = mp.mpmathify(sp.N(q_, 40)); wn = mp.expj(2*mp.pi/3)
Ph = lambda mm: mm*mm + pn*mm + qn
dl = lambda mm: (2*mm + pn)/Ph(mm)
z9 = lambda mm: 9*mm**3*(1-mm)
ptsm = mp.linspace(0, 1, 9)
br = lambda f: mp.im(mp.quad(lambda mm: f(mm)*dl(mm), ptsm))
X0n = br(mp.log); X1n = br(lambda mm: mp.log(1-mm)); lamn = mp.pi*mp.log(3)
An = lambda zz: mp.atanh(mp.sqrt(zz))/mp.sqrt(zz) if zz > 0 else mp.mpf(1)
ImLamn = -br(lambda mm: mp.log(1-z9(mm))); ImYn = br(lambda mm: An(z9(mm)))
Jn = mp.quad(lambda s_: mp.atanh(3*s_/(1+s_*s_)**2), [0, mp.mpf(1)/2, 1, 3, 20, mp.inf])
check("[num] theta(0) = 2pi/3, theta(1) = 0, <1> = -2pi/3", small(mp.arg(Ph(0)) - 2*mp.pi/3) and small(mp.arg(Ph(1))) and small(br(lambda mm: 1) + 2*mp.pi/3))
subsn = lambda e_: mp.mpmathify(sp.N(e_.subs({X0: sp.Float(str(X0n), 40), X1: sp.Float(str(X1n), 40), lam: sp.Float(str(lamn), 40),
                                             c2: sp.Float(str(c2n), 40), J: sp.Float(str(Jn), 40)}), 34))
check("[num] (5.10): <log|Phi|> = X_1 + lam/3 + c_2/2", small(br(lambda mm: mp.log(abs(Ph(mm)))) - (X1n + lamn/3 + c2n/2)))
check("[num] (5.11): Im Lambda_0 = typeset expression", small(ImLamn - subsn(ImLam)))
check("[num] (5.16): Im Y_1 = typeset expression", small(ImYn - subsn(ImY)))
check("[num] J = (3/2) int_0^1 (3-4m)/(1-z) dm", small(Jn - 1.5*mp.quad(lambda mm: (3-4*mm)/(1-z9(mm)), ptsm)))
check("[num] Lemma 5.2: 3 X_0 + X_1 = 4 lam/3 - (4/3) c_1", small(3*X0n + X1n - (4*lamn/3 - 4*c1n/3)))
rts = mp.polyroots([1, pn, qn], maxsteps=200, extraprec=200)
if mp.re(rts[0]) < 0: rts = rts[::-1]
eta = [r_/(r_-1) for r_ in rts]
check("[num] m_1, m_2, arg eta_1, arg eta_2 as printed; eta_1 eta_2 = omega; (5.19): arg eta_1 + arg eta_2 = 2pi/3",
      abs(rts[0] - mp.mpc('0.7544', '-0.0703')) < 1e-4 and abs(rts[1] - mp.mpc('-0.2544', '0.3590')) < 1e-4
      and abs(mp.arg(eta[0]) - 2.7700) < 1e-4 and abs(mp.arg(eta[1]) + 0.6756) < 1e-4
      and small(eta[0]*eta[1] - wn) and small(mp.arg(eta[0]) + mp.arg(eta[1]) - 2*mp.pi/3))
check("[num] Im[3 Li2(1/m_i) - Li2(1/(1-m_i))] = -4 D(m_i) + log 9 * arg eta_i  (i = 1, 2); D(eta_i) = -D(m_i)",
      all(small(mp.im(3*Li(1/r_) - Li(1/(1-r_))) - (-4*Dbw(r_) + mp.log(9)*mp.arg(e_))) and small(Dbw(e_) + Dbw(r_))
          for r_, e_ in zip(rts, eta)))
S0n = Dbw(eta[0]) + Dbw(eta[1])
check("[num] S_0 = c_2 - c_1 = -c_1/3;  D(1-w) = -c_2, D(-w) = -c_1, D(-w^2) = c_1, D(1-w^2) = c_2;  D(u(0)) = c_2",
      small(S0n - (c2n - c1n)) and small(S0n + c1n/3) and small(Dbw(1-wn) + c2n) and small(Dbw(-wn) + c1n)
      and small(Dbw(-wn**2) - c1n) and small(Dbw(1-wn**2) - c2n) and small(Dbw(1/(1-wn)) - c2n))
# base-9 series with weights
NB = 1700
sums = dict(one=0, k1=0, Ha=0, Hb=0, Hc=0, ImE=0)
for kk in range(1, NB+1):
    sk = mp.mpf(9)**kk/(kk*(3*kk-1)*(3*kk-2)*mp.binomial(4*kk, kk)); Pk = 13*kk*kk - 15*kk + 2
    sums['one'] += Pk*sk; sums['k1'] += (4*kk-1)*sk
    sums['Ha'] += Pk*mp.harmonic(kk-1)*sk; sums['Hb'] += Pk*mp.harmonic(2*kk-1)*sk; sums['Hc'] += Pk*mp.harmonic(4*kk-1)*sk
    sums['ImE'] += (12-4*kk)/(3*mp.sqrt(3))*sk
c32 = 3*mp.sqrt(3)/2
check("[num] (5.6): sum P H_{k-1} s_k = -(3 sqrt3/2) * 3 Im Lambda_0", small(sums['Ha'] + c32*3*ImLamn))
check("[num] (5.7): sum P (H_{2k-1}-H_{k-1}) s_k = -(3 sqrt3/2) * 3 (Im Y_1 - Im Lambda_0/2)", small(sums['Hb'] - sums['Ha'] + c32*3*(ImYn - ImLamn/2)))
check("[num] (5.8)-(5.9): sum P (H_{4k-1}-H_{k-1}) s_k = -(3 sqrt3/2)(-3 X_1 + sum Im E_k)", small(sums['Hc'] - sums['Ha'] + c32*(-3*X1n + sums['ImE'])))
check("[num] (5.17): sum (4k-1) s_k = (9/4) J;  Remark 5.3(c): sum P s_k = 9 pi/sqrt3", small(sums['k1'] - 2.25*Jn) and small(sums['one'] - 9*mp.pi/mp.sqrt(3)))

# ------------------------------------------------------------------ Section 6
print("== Section 6 (Theorem C)")
NT = 13
xs = sp.Symbol('xs')
Gs = sp.Integer(1)
for _ in range(NT+1): Gs = sp.series(1 + xs*Gs**4, xs, 0, NT+1).removeO()
cf = lambda e_, n: sp.Poly(sp.expand(e_), xs).coeff_monomial(xs**n)
G2s = sp.expand(Gs**2)
check("G = 1 + x G^4: [x^k]G = binom(4k,k)/(3k+1), [x^k]G^2 = 2(4k+1)binom(4k,k)/((3k+1)(3k+2)) = (2/(4k+2)) binom(4k+2,k)  (k < %d)" % NT,
      all(cf(Gs, n) == R(sp.binomial(4*n, n), 3*n+1) and cf(G2s, n) == R(2*(4*n+1)*sp.binomial(4*n, n), (3*n+1)*(3*n+2))
          and cf(G2s, n) == R(2*sp.binomial(4*n+2, n), 4*n+2) for n in range(NT)))
xG = (G-1)/G**4; Gp = 1/sp.diff(xG, G)
check("G' = G^4/(1-4xG^3);  3xG' + G = G/(4-3G);  G^2/2 = -(1/3)G + (5/3)(3G^2+2G)/10",
      zero(Gp - G**4/(1-4*xG*G**3)) and zero(3*xG*Gp + G - G/(4-3*G)) and zero(G**2/2 - (-G/3 + R(5, 3)*(3*G**2+2*G)/10)))
check("partial fractions as typeset", zero((4*k+1)/((3*k+1)*(3*k+2)) - E['pf2C']) and zero(lit("11k^2+8k+1")/((3*k+1)*(3*k+2)) - E['pf1C']))
FC = E['FC']
check("(6.2): (11/9) G/(4-3G) - (4/9) G - (5/9)(3G^2+2G)/10 = typeset F; Taylor coefficients (k < %d)" % (NT-1),
      zero(R(11, 9)*G/(4-3*G) - R(4, 9)*G - R(5, 9)*(3*G**2+2*G)/10 - FC)
      and all(cf(sp.series(FC.subs(G, Gs), xs, 0, NT-1).removeO(), n) == R((11*n*n+8*n+1)*sp.binomial(4*n, n), (3*n+1)*(3*n+2)) for n in range(NT-1)))
tau = E['tauC']; cub = E['cubC']
check("tau' as typeset; (1+g^2)^2 - 4g = (g-1)(cubic); tau(1/sqrt3) = 3 sqrt3/4; cubic < 0 at 0, > 0 at 1/sqrt3, increasing",
      zero(sp.diff(tau, g) - E['dtauC']) and sp.expand((1+g**2)**2 - 4*g - (g-1)*cub) == 0
      and sp.simplify(tau.subs(g, 1/r3) - 3*r3/4) == 0 and cub.subs(g, 0) < 0 and sp.simplify(cub.subs(g, 1/r3)) > 0
      and sp.expand(sp.diff(cub, g) - (3*g**2+2*g+3)) == 0)
check("Lemma 6.1: xi' = (4-3 gamma)/gamma^5; xi(4/3) = 27/256; xi(1+g^2) = g^2/(1+g^2)^4 = tau^2/16",
      zero(sp.diff(xG, G) - (4-3*G)/G**5) and xG.subs(G, R(4, 3)) == R(27, 256) and zero(xG.subs(G, 1+g**2) - tau**2/16))
Ft = FC.subs(G, 1+g**2)
check("(6.3): 1 - F~(g) = typeset numerator / (2(3g^2-1))", zero(1 - Ft - E['oneFC']/(2*(3*g**2-1))))
wC = E['wC']
check("(6.4): 1/(1-tau) + (3/4) 4 tau/(1-tau^2) = (1+4tau)/(1-tau^2);  -(1-F~) tau' (1+4 tau)/(1-tau^2) = typeset w",
      zero(1/(1-tau) + 3*tau/(1-tau**2) - (1+4*tau)/(1-tau**2)) and zero(-(1-Ft)*sp.diff(tau, g)*(1+4*tau)/(1-tau**2) - wC))
check("(6.5): (1+g^2)^2 tau = 4g; d/dg[(1/2)(1+g^2)^2 tau - 8g + 8 arctan g] = (1/2)(1+g^2)^2 tau'",
      zero((1+g**2)**2*tau - 4*g) and zero(sp.diff((1+g**2)**2*tau/2 - 8*g + 8*sp.atan(g), g) - (1+g**2)**2*sp.diff(tau, g)/2))
Wg = 2*g + 10*sp.log(1-g) + 6*sp.log(1+g) - 8*sp.log(1+g**2)
check("W' = w;  dlog tau = (1/g - 4g/(1+g^2)) dg;  d/dg(-6g + 8 arctan g) = 2g(1/g - 4g/(1+g^2))",
      zero(sp.diff(Wg, g) - wC) and zero(sp.diff(tau, g)/tau - (1/g - 4*g/(1+g**2)))
      and zero(sp.diff(-6*g + 8*sp.atan(g), g) - 2*g*(1/g - 4*g/(1+g**2))))
V = E['VC']
check("(6.7): 1 - V, 1 + V, tau = V^2/g;  hence dlog tau = 2 dlog V - dlog g",
      zero(1-V - (1-g)**2/(1+g**2)) and zero(1+V - (1+g)**2/(1+g**2)) and zero(tau - V**2/g))
pv = sp.Poly(v**3+v**2+v-1, v)
def red(e_):
    n_, d_ = sp.fraction(sp.together(e_)); n_ = sp.Poly(n_, v); d_ = sp.Poly(d_, v)
    return (n_*sp.invert(d_, pv)).rem(pv)
eqv = lambda a_, b_: red(a_ - b_).is_zero
check("nu: v^4 - 2v + 1 = (v-1)(v^3+v^2+v-1); g_0 = nu^2 is a root of the cubic; V(nu^2) = nu  (in Q(nu))",
      sp.expand(v**4 - 2*v + 1 - (v-1)*(v**3+v**2+v-1)) == 0 and eqv(cub.subs(g, v**2), 0) and eqv(V.subs(g, v**2), v) and pv.is_irreducible)
rel_nu = [(1-v, v**2*(1+v)), (1-v**2, v**2*(1+v)**2), (1-v**3, v*(1+v)), (1-v**4, v**3*(1+v)**4), (2, v*(1+v)**3),
          (1+v**2, 2/(1+v)), (1+v**4, 2*v), (1-v/(1+v)**2, 1/(v*(1+v)**2)), (1-v**2/(1+v)**3, 1/(v**2*(1+v)**3))]
for texs in (r"1-\nu=\nu^2(1+\nu)", r"1-\nu^2=\nu^2(1+\nu)^2", r"1-\nu^3=\nu(1+\nu)", r"1-\nu^4=\nu^3(1+\nu)^4", r"2=\nu(1+\nu)^3",
             r"1+\nu^2=\frac{2}{1+\nu}", r"1+\nu^4=2\nu", r"1-\frac{\nu}{(1+\nu)^2}=\frac{1}{\nu(1+\nu)^2}",
             r"1-\frac{\nu^2}{(1+\nu)^3}=\frac{1}{\nu^2(1+\nu)^3}"):
    lhs_, rhs_ = texs.split('=')
    check("(6.12) as typeset: " + texs, texs in SRC and eqv(tex2sympy(lhs_), tex2sympy(rhs_)))
x2, x3, x4 = v/(1+v), v**2/(1+v**2), v**4/(1+v**4)
check("x_3 = (1-nu)/2 = nu/(1+nu)^2;  x_4 = nu^3/2 = nu^2/(1+nu)^3",
      eqv(x3, (1-v)/2) and eqv(x3, v/(1+v)**2) and eqv(x4, v**3/2) and eqv(x4, v**2/(1+v)**3))
a_, b_ = sp.symbols('a b')
check("log-products cancel: -5a(2a+b) - 7ab - 6a(a+2b) + 8a(2a+3b) = 0", sp.expand(-5*a_*(2*a_+b_) - 7*a_*b_ - 6*a_*(a_+2*b_) + 8*a_*(2*a_+3*b_)) == 0)
names = {'nu': v, '1-nu': 1-v, 'nu2': v**2, 'nu3': v**3, 'nu4': v**4, 'x2': x2, 'x3': x3, 'x4': x4, 'half': R(1, 2)}
def name(e_):
    r_ = [n_ for n_, val in names.items() if eqv(e_, val)]
    assert len(r_) == 1, e_
    return r_[0]
import collections
typeset_rows = [((x3, x2), ['x4', 'nu3', 'nu2']), ((v**2, v**2), ['nu4', 'x3', 'x3']), ((x2, 1-v), ['nu3', 'x3', 'x2']),
                ((R(1, 2), v**3), ['x4', '1-nu', 'nu4']), ((v, v**2), ['nu3', '1-nu', 'nu3'])]
tot = collections.Counter(); rows_ok = True
for coef, ((xx_, yy_), rhs_names) in zip([-14, -10, 12, 10, 6], typeset_rows):
    got = sorted(name(z_) for z_ in (xx_*yy_, xx_*(1-yy_)/(1-xx_*yy_), yy_*(1-xx_)/(1-xx_*yy_)))
    rows_ok &= got == sorted(rhs_names)
    tot[name(xx_)] += coef; tot[name(yy_)] += coef
    for n_ in rhs_names: tot[n_] -= coef
tot = {n_: c_ for n_, c_ in tot.items() if c_}
check("(r_1)-(r_5): right-hand arguments as typeset (exact in Q(nu))", rows_ok)
check("-14 r_1 - 10 r_2 + 12 r_3 + 10 r_4 + 6 r_5 = 6L(nu) - 4L(1-nu) - 14L(x_2) - 6L(x_3) + 4L(x_4) + 10L(1/2);  4/6 - 10/12 = -1/6",
      tot == {'nu': 6, '1-nu': -4, 'x2': -14, 'x3': -6, 'x4': 4, 'half': 10} and R(4, 6) - R(10, 12) == -R(1, 6))
# numerics for Section 6
g0 = mp.findroot(lambda z_: z_**3 + z_**2 + 3*z_ - 1, 0.3); nu = mp.sqrt(g0)
ak = lambda n: mp.binomial(4*n, n)*(11*n*n+8*n+1)/((3*n+1)*(3*n+2)*mp.mpf(16)**n)
ck = lambda n: mp.binomial(4*n, n)*(4*n+1)/((2*n+1)*(3*n+1)*(3*n+2)*mp.mpf(16)**n)
h2 = lambda n: mp.zeta(2) - mp.zeta(2, n+1) if n > 0 else mp.mpf(0)
NC = 220
SP = sum(ak(n)*(h2(2*n) + 0.75*h2(n)) for n in range(NC)); SC = sum(ck(n) for n in range(NC))
check("[num] sum a_k = 1;  G(1/16) = 1 + g_0^2  (Lemma 6.1 at g = g_0)", small(sum(ak(n) for n in range(NC)) - 1)
      and small(sum(mp.binomial(4*n, n)/((3*n+1)*mp.mpf(16)**n) for n in range(NC)) - (1+g0**2)))
tf = lambda z_: 4*z_/(1+z_*z_)**2
wf = sp.lambdify(g, wC, 'mpmath')
gp = [0, g0/8, g0/2, g0]
check("[num] (6.4): S_P = int_0^{g_0} log tau * w dg;  (6.5): S_C = 8 arctan g_0 - 6 g_0",
      small(SP - mp.quad(lambda z_: mp.log(tf(z_))*wf(z_), gp)) and small(SC - (8*mp.atan(g0) - 6*g0)))
Qn = mp.quad(lambda z_: (10*mp.log(1-z_) + 6*mp.log(1+z_) - 8*mp.log(1+z_*z_))*(1/z_ - 4*z_/(1+z_*z_)), gp)
check("[num] (6.6): S_P + S_C = -Q", small(SP + SC + Qn))
check("[num] nu = V(g_0), nu^2 = g_0, nu^3+nu^2+nu = 1;  Q = -10Li2(nu) - 6Li2(-nu) + 10Li2(g_0) + 6Li2(-g_0) - 4Li2(-g_0^2)",
      small(2*g0/(1+g0**2) - nu) and small(nu**3+nu**2+nu-1)
      and small(Qn - (-10*Li(nu) - 6*Li(-nu) + 10*Li(g0) + 6*Li(-g0) - 4*Li(-g0**2))))
lhs_trib = 10*Li(nu) + 14*Li(-nu) + 6*Li(-nu**2) - 4*Li(-nu**4)
check("[num] (6.8): Q = 10Li2(nu) + 14Li2(-nu) + 6Li2(-nu^2) - 4Li2(-nu^4);  (6.9): = -pi^2/6;  (1.3): S_P + S_C = pi^2/6",
      small(Qn - lhs_trib) and small(lhs_trib + mp.pi**2/6) and small(SP + SC - mp.pi**2/6))
check("[num] Lewin (6.10), (6.11) as typeset",
      small(Li(nu**4) - (3*Li(nu**2) + 4*Li(nu) - mp.pi**2/2 + 4*mp.log(nu)**2))
      and small(Li(nu**8) - (4*Li(nu**4) - Li(nu**2) - 4*Li(nu) + mp.pi**2/3 - 2*mp.log(nu)**2)))
a4, a2, a1, a8, LL, PI2 = sp.symbols('a4 a2 a1 a8 LL PI2')
lw = 10*a1 + 14*(a2/2 - a1) + 6*(a4/2 - a2) - 4*(a8/2 - a4)
st1 = sp.expand(lw.subs(a8, 4*a4 - a2 - 4*a1 + PI2/3 - 2*LL))
check("Section 6.4 (formal): duplication gives -4Li2(nu) + Li2(nu^2) + 7Li2(nu^4) - 2Li2(nu^8); after (6.11): 4Li2(nu) + 3Li2(nu^2) - Li2(nu^4) - 2pi^2/3 + 4log^2 nu; after (6.10): -pi^2/6",
      sp.expand(lw - (-4*a1 + a2 + 7*a4 - 2*a8)) == 0 and sp.expand(st1 - (4*a1 + 3*a2 - a4 - 2*PI2/3 + 4*LL)) == 0
      and sp.expand(st1.subs(a4, 3*a2 + 4*a1 - PI2/2 + 4*LL) + PI2/6) == 0)
x2n, x3n, x4n = nu/(1+nu), (1-nu)/2, nu**3/2
check("[num] (6.13): LHS(6.9) = 10L(nu) - 14L(x_2) - 6L(x_3) + 4L(x_4);  Landen in Rogers form",
      small(lhs_trib - (10*Lr(nu) - 14*Lr(x2n) - 6*Lr(x3n) + 4*Lr(x4n)))
      and small(Li(-nu) + Lr(nu/(1+nu)) + mp.log(nu)*mp.log(1+nu)/2))
vn = {'nu': nu, '1-nu': 1-nu, 'nu2': nu**2, 'nu3': nu**3, 'nu4': nu**4, 'x2': x2n, 'x3': x3n, 'x4': x4n, 'half': mp.mpf(1)/2}
check("[num] (r_1)-(r_5) hold numerically",
      all(small(Lr(mp.mpmathify(sp.N(xx_.subs(v, sp.Float(str(nu), 40)), 34))) + Lr(mp.mpmathify(sp.N(sp.sympify(yy_).subs(v, sp.Float(str(nu), 40)), 34)))
                - sum(Lr(vn[n_]) for n_ in rhs_names)) for (xx_, yy_), rhs_names in typeset_rows))

print()
if ok:
    print("paper_check.py: ALL PASS -- the formulas of the paper, as typeset, re-verified")
else:
    print("paper_check.py: SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
