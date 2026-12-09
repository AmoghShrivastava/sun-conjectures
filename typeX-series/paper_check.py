#!/usr/bin/env python3
"""
paper_check.py -- guard against transcription errors in paper/sun_typeX.tex.

Every formula of the LaTeX source that carries data used in the proofs is enclosed between the comment lines
    %%CHECK name
    ...
    %%END
This script extracts the TeX between the markers, converts it to a sympy expression with a small
TeX-to-expression translator, and re-verifies it -- exactly as typeset -- against the certificate files,
the data used by the verification scripts (verify/common.py) and fresh exact computations.  Formulas displayed
outside such markers are checked through lit(): the literal TeX string must occur in the source and is parsed
by the same translator.

Usage:  python3 paper_check.py [path/to/sun_typeX.tex]
Requires: sympy, mpmath.  Exit status is nonzero on any failure.
"""
import os
import re
import sys
import sympy as sp
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "verify"))
from common import check, finish, curve, load_cert, H_coeffs, LEVEL, R5, PSI, MU5, T, T1, k, p

TEX = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "paper", "sun_typeX.tex")
SRC = open(TEX, encoding="utf-8").read()

# ------------------------------------------------------------------ TeX -> sympy
n, u, x, Y, z, a, b, Xs, Qs, eps, th = sp.symbols('n u x Y z a b X Q eps theta')
NAMED = {'EPS': eps, 'TH': th, 'PI': sp.pi, 'UA': sp.Symbol('U0'), 'UB': sp.Symbol('U1'), 'VA': sp.Symbol('V0'), 'VB': sp.Symbol('V1'),
         'WA': sp.Symbol('W0'), 'AA': sp.Symbol('a1'), 'AB': sp.Symbol('a2'), 'XP': sp.Symbol('xp'), 'YP': sp.Symbol('Yp'),
         'AL': sp.Symbol('alpha'), 'BE': sp.Symbol('beta')}
PRE = [(r'\varepsilon', '@EPS@'), (r'\theta', '@TH@'), (r'\pi', '@PI@'), ('U_{k+1}', '@UB@'), ('U_k', '@UA@'), ('V_{k+1}', '@VB@'), ('V_k', '@VA@'),
       ('W_k', '@WA@'), ('a_{n-1}', '@AA@'), ('a_{n-2}', '@AB@'), ("x'", '@XP@'), ("Y'", '@YP@'), (r'\alpha_k', '@AL@'), (r'\beta_k', '@BE@')]
LETTERS = {'k': k, 'n': n, 'p': p, 't': T, 'u': u, 'x': x, 'Y': Y, 'z': z, 'a': a, 'b': b, 'X': Xs, 'Q': Qs}

def _arg(s, i):
    """argument of a TeX macro starting at s[i]: a {group} or a single character; returns (content, next index)"""
    if s[i] == '{':
        depth = 0
        for j in range(i, len(s)):
            if s[j] == '{': depth += 1
            elif s[j] == '}':
                depth -= 1
                if depth == 0: return s[i+1:j], j + 1
        raise ValueError("unbalanced braces: " + s)
    return s[i], i + 1
def tex2sympy(src):
    s = src
    for a_, b_ in PRE: s = s.replace(a_, b_)
    for junk in (r'\\\\', r'\\,', r'\;', r'\\!', r'\\qquad', r'\\quad', r'\\notag', r'\\bigl', r'\\bigr', r'\\Bigl', r'\\Bigr', r'\\left', r'\\right', r'&', r'\s+'):
        s = re.sub(junk, '', s)
    s = s.replace(r'\cdot', '*').replace(r'\dfrac', r'\frac').replace(r'\tfrac', r'\frac')
    while True:
        m = re.search(r'\\frac', s)
        if not m: break
        num, j = _arg(s, m.end()); den, j2 = _arg(s, j)
        s = s[:m.start()] + "((" + num + ")/(" + den + "))" + s[j2:]
    while True:
        m = re.search(r'\\sqrt', s)
        if not m: break
        arg, j = _arg(s, m.end())
        s = s[:m.start()] + "sqrt(" + arg + ")" + s[j:]
    while True:
        m = re.search(r'\^', s)
        if not m: break
        arg, j = _arg(s, m.end())
        s = s[:m.start()] + "**(" + arg + ")" + s[j:]
    assert '\\' not in s and '{' not in s and '}' not in s, "untranslated TeX: " + s
    toks = re.findall(r'\d+|\*\*|sqrt|@[A-Z]+@|[A-Za-z]|[-+*/()]', s)
    assert ''.join(toks) == s, "untokenisable: %r (from %r)" % (s, src)
    out = []; loc = {'sqrt': sp.sqrt}
    prev_atom = False            # previous token was a number, a symbol or ')'
    for tk in toks:
        atom = tk.isdigit() or tk.startswith('@') or (tk.isalpha() and tk != 'sqrt')
        if prev_atom and (atom or tk in ('(', 'sqrt')): out.append('*')
        if tk.startswith('@'):
            nm = 'N_' + tk.strip('@'); loc[nm] = NAMED[tk.strip('@')]; out.append(nm)
        elif atom and tk.isalpha():
            assert tk in LETTERS, "unknown symbol %r in %r" % (tk, src)
            loc['L_' + tk] = LETTERS[tk]; out.append('L_' + tk)
        else:
            out.append(tk)
        prev_atom = atom or tk == ')'
    fix = lambda q: q in ('*', '**', '+', '-', '/', '(', ')', 'sqrt') or q.isdigit() or q.startswith(('N_', 'L_'))
    assert all(fix(q) for q in out)
    return sp.sympify(''.join(out), locals=loc, rational=True)

FR = {m.group(1): m.group(2) for m in re.finditer(r'^%%CHECK (\w+)\n(.*?)\n%%END', SRC, re.S | re.M)}
print("paper_check.py: extracted %d marked formulas from %s" % (len(FR), os.path.relpath(TEX, HERE)))
E = {name: tex2sympy(body) for name, body in FR.items()}
def lit(texstr, parse=True):
    """A formula typeset outside the markers: it must literally occur in the source."""
    if texstr not in SRC:
        check("literal occurs in the TeX source: " + texstr, False)
        return sp.nan
    return tex2sympy(texstr) if parse else None
zero = lambda e: sp.cancel(sp.together(e)) == 0
same = lambda e1, e2: sp.simplify(sp.radsimp(sp.simplify(e1 - e2))) == 0
expected = ("rhsX1 rhsX2 rhsX3 LA LB recA recB xA YA zA c0A c1A c2A QB xB YB zB c0B c1B c2B recU recV recW "
            "bAG0 bAG1 bAG2 nBG0 nBG1 bBG2 bAS0 bAS1 X10 X6 G10 R10 e410 Nj10 Dj10 W10 r5 G6 R6 e46 Nj6 Dj6 W6 Psi mu5 "
            "fac10 fac6 t0a t0b X0a W0a R0a lama rhoa X0b W0b R0b lamb rhob facPsi bc ac X0c W0c R0c Psia dadb d2adb2 "
            "Ga Gb Ra r5b mc dlogm kappa lamc rhoc multX3 multX2 A2X1").split()
check("all %d expected marked formulas are present, and no others" % len(expected), sorted(expected) == sorted(FR), sorted(set(expected) ^ set(FR)))

# ------------------------------------------------------------------ Section 1: statements
print("== Theorem 1.1 (statements)")
mp.mp.dps = 60
def T_list(bb, cc, N):
    Tl = [1, bb]; d = bb*bb - 4*cc
    for m in range(1, N): Tl.append(((2*m + 1)*bb*Tl[m] - m*d*Tl[m-1])//(m + 1))
    return Tl
pat = re.compile(r'\\sum_\{k=0\}\^\{\\infty\}\\frac\{(\d+)k\+(\d+)\}\{\((-?)(\d+)\^2\)\^k\}\\binom\{2k\}\{k\}T_k\((-?\d+),(-?\d+)\)T_\{2k\}\((-?\d+),(-?\d+)\)&=\n%%CHECK (rhsX\d)')
stm = pat.findall(SRC)
check("the three statements (X1)-(X3) are found in the source", len(stm) == 3 and [s_[-1] for s_ in stm] == ['rhsX1', 'rhsX2', 'rhsX3'])
want = {'rhsX1': (24, 5, 76**2, 1, -12, 8, -3), 'rhsX2': (585, 136, -85**2, 8, -9, 7, -9), 'rhsX3': (16, 3, -202**2, 19, -20, 9, -5)}
pts = {}
for a1, a0, sgn, base, b1, c1, b2, c2, nm in stm:
    a1, a0, b1, c1, b2, c2 = map(int, (a1, a0, b1, c1, b2, c2)); m = int(base)**2*(-1 if sgn else 1)
    check("(%s) as typeset has Sun's parameters %s" % (nm[3:], (want[nm],)), (a1, a0, m, b1, c1, b2, c2) == want[nm])
    N = 220; T1l = T_list(b1, c1, N); T2l = T_list(b2, c2, 2*N)
    sm = mp.mpf(0)
    for kk in range(N): sm += mp.mpf((a1*kk + a0)*sp.binomial(2*kk, kk)*T1l[kk]*T2l[2*kk])/mp.mpf(m)**kk
    rhs = mp.mpf(sp.N(E[nm], 70))
    check("(%s): typeset right-hand side agrees numerically with the series (220 terms)" % nm[3:], abs(sm - rhs) < mp.mpf(10)**-45, mp.nstr(abs(sm - rhs), 3))
    d = b1*b1 - 4*c1; ds = b2*b2 - 4*c2
    pts[nm[3:]] = (sp.Rational(b1)/sp.sqrt(d), sp.Rational(b2*b2, ds), sp.sqrt(d)*ds/sp.Integer(m))
typeset_pts = {'X1': [lit(r"\tfrac{1}{7}"), lit(r"\tfrac{16}{19}"), lit(r"\tfrac{7}{76}")],
               'X2': [lit(r"\tfrac{4}{5}"), lit(r"\tfrac{49}{85}"), lit(r"-\tfrac{2}{17}")],
               'X3': [lit(r"\tfrac{19}{21}"), lit(r"\tfrac{81}{101}"), lit(r"-\tfrac{21}{404}")]}
lit(r"(x,y^2,z)=\Bigl(\tfrac{1}{7},\tfrac{16}{19},\tfrac{7}{76}\Bigr)", False); lit(r"(x,y^2,z)=\Bigl(\tfrac{4}{5},\tfrac{49}{85},-\tfrac{2}{17}\Bigr)", False)
lit(r"(x,y^2,z)=\Bigl(\tfrac{19}{21},\tfrac{81}{101},-\tfrac{21}{404}\Bigr)", False)
check("(2.1): the points (x, y^2, z) of the three series", all(tuple(typeset_pts[nm]) == pts[nm] for nm in pts))

# ------------------------------------------------------------------ Section 2
print("== Section 2 (operators, curves, closed forms)")
A = curve('A'); B = curve('B')
h = sp.symbols('h0:4')
def op_apply(L, v):
    """typeset operator (polynomial in theta and u, u to the left) applied to h: theta^i h -> h_i"""
    P = sp.Poly(sp.expand(L), th)
    return sum(cf.subs(u, v)*h[i] for (i,), cf in P.terms())
v = sp.Symbol('v')
check("(2.2) L_A as typeset = operator used by the scripts", sp.expand(op_apply(E['LA'], v) - A['ode'](v, *h)) == 0)
check("(2.3) L_B as typeset = operator used by the scripts", sp.expand(op_apply(E['LB'], v) - B['ode'](v, *h)) == 0)
def rec_from_op(L):
    """n^3 a_n = ... from the coefficient of u^n of L(sum a_n u^n)"""
    P = sp.Poly(sp.expand(L), u)
    c0_, c1_, c2_ = [P.coeff_monomial(u**j) for j in range(3)]
    assert sp.expand(c0_ - th**3) == 0
    return sp.expand(-c1_.subs(th, n - 1)*NAMED['AA'] - c2_.subs(th, n - 2)*NAMED['AB'])
for nm, L, rc in (("A", 'LA', 'recA'), ("B", 'LB', 'recB')):
    check("Lemma 2.1: recurrence for L_%s as typeset follows from the typeset operator" % nm, sp.expand(rec_from_op(E[L]) - E[rc]) == 0)
    coeffs = H_coeffs(nm, 40)
    check("Lemma 2.1: typeset recurrence for L_%s reproduces the coefficients of H_%s (n < 40)" % (nm, nm),
          all(nn**3*coeffs[nn] == E[rc].subs({n: nn, NAMED['AA']: coeffs[nn-1], NAMED['AB']: coeffs[nn-2] if nn > 1 else 0}) for nn in range(1, 40)))
check("Lemma 2.1(ii): leading coefficients (1-16u)(1+4u) and (1-4u)(1-16u)",
      sp.expand(sp.Poly(sp.expand(E['LA']), th).coeff_monomial(th**3) - lit(r"(1-16u)(1+4u)")) == 0 and sp.expand(lit(r"(1-12u-64u^2)") - lit(r"(1-16u)(1+4u)")) == 0
      and sp.expand(sp.Poly(sp.expand(E['LB']), th).coeff_monomial(th**3) - lit(r"(1-4u)(1-16u)")) == 0 and sp.expand(lit(r"(1-20u+64u^2)") - lit(r"(1-4u)(1-16u)")) == 0)
sA = {eps: p}; sB = {Xs: p, Qs: E['QB'].subs(Xs, p)}
check("(2.4) curve A: x, Y, z as typeset", all(zero(E[nm].subs(sA) - A[key]) for nm, key in (('xA', 'x'), ('YA', 'Y'), ('zA', 'z'))))
check("Theorem 2.3: c_0, c_1, c_2 for curve A as typeset", all(zero(E[nm].subs(sA) - A[key]) for nm, key in (('c0A', 'c0'), ('c1A', 'c1'), ('c2A', 'den'))))
check("(2.6) curve B: Q, x, Y, z as typeset", all(zero(E[nm].subs(sB) - B[key]) for nm, key in (('xB', 'x'), ('YB', 'Y'), ('zB', 'z'))))
check("Theorem 2.4: c_0, c_1, c_2 for curve B as typeset", all(zero(E[nm].subs(sB) - B[key]) for nm, key in (('c0B', 'c0'), ('c1B', 'c1'), ('c2B', 'den'))))
check("Theorems 2.3/2.4: radicands 1+4eps^2 and Q/(1-4X)", zero(lit(r"\sqrt{1+4\varepsilon^2}")**2 - A['A2'].subs(p, eps)) and zero(lit(r"\sqrt{\frac{Q}{1-4X}}")**2 - B['A2'].subs(p, Xs).subs(E['QB'], Qs))
      or zero(lit(r"\sqrt{\frac{Q}{1-4X}}")**2 .subs(Qs, E['QB']) - B['A2'].subs(p, Xs)))
check("(2.5): x_A, Y_A, z_A at eps = 1/n", zero(A['x'].subs(p, 1/n) - lit(r"\frac{n-1}{n+1}")) and zero(A['Y'].subs(p, 1/n) - lit(r"\frac{(n-2)^2}{n^2+4}"))
      and zero(A['z'].subs(p, 1/n) + lit(r"\frac{n+1}{n^2+4}")) and zero(A['A2'].subs(p, 1/n) - (lit(r"\frac{\sqrt{n^2+4}}{n}")**2)))
ptA20 = tuple(A[q].subs(p, sp.Rational(1, 20)) for q in 'xYz'); ptA9 = tuple(A[q].subs(p, sp.Rational(1, 9)) for q in 'xYz')
X0 = lit(r"\frac{2-\sqrt3}{8}")
ptB = tuple(sp.radsimp(sp.simplify(B[q].subs(p, X0))) for q in 'xYz')
check("curve A at eps = 1/20 and 1/9 gives the points (X3), (X2); curve B at X_0 = (2-sqrt3)/8 gives (-1/7, 16/19, -7/76); 64 X_0^2 - 32 X_0 + 1 = 0",
      ptA20 == pts['X3'] and ptA9 == pts['X2'] and ptB == (-pts['X1'][0], pts['X1'][1], -pts['X1'][2]) and sp.expand(64*X0**2 - 32*X0 + 1) == 0
      and ptB == (lit(r"-\frac17"), lit(r"\frac{16}{19}"), lit(r"-\frac7{76}")))
check("Remark 2.5: both curves lie on y^2 = 1 + 2z(x+1)", zero(A['Y'] - 1 - 2*A['z']*(A['x'] + 1)) and zero(B['Y'] - 1 - 2*B['z']*(B['x'] + 1)) and all(P_[1] == 1 + 2*P_[2]*(P_[0] + 1) for P_ in (ptA20, ptA9, ptB)))

# ------------------------------------------------------------------ Section 3
print("== Section 3 (telescoping)")
xx, yy = sp.symbols('xx yy')
def UVW(kk):
    inY = lambda P: sum(cf*Y**(i//2) for (i,), cf in sp.Poly(P, yy).terms())
    return sp.legendre(kk, x), inY(sp.legendre(2*kk, yy)), inY(sp.expand(yy*sp.legendre(2*kk + 1, yy)))
ok = True; okd = True
al = lit(r"\dfrac{(k+1)x'}{x^2-1}"); be = lit(r"\dfrac{(2k+1)Y'}{2Y(Y-1)}")
dU0 = lit(r"\alpha_k(U_{k+1}-xU_k)"); dU1 = lit(r"\alpha_k(xU_{k+1}-U_k)"); dV = lit(r"\beta_k(W_k-YV_k)"); dW = lit(r"\frac{Y'}{2Y}W_k+\beta_kY(W_k-V_k)")
N_ = NAMED
for kk in range(6):
    U0, V0, W0 = UVW(kk); U1, V1, W1 = UVW(kk + 1); U2 = sp.legendre(kk + 2, x)
    sub = {N_['UA']: U0, N_['UB']: U1, N_['VA']: V0, N_['VB']: V1, N_['WA']: W0, k: kk}
    ok &= zero(E['recU'].subs(sub) - U2) and zero(E['recV'].subs(sub) - V1) and zero(E['recW'].subs(sub) - W1)
    # derivatives along a generic curve: d/dp x = xp, d/dp Y = Yp
    sd = dict(sub); sd.update({N_['AL']: al.subs(k, kk), N_['BE']: be.subs(k, kk)})
    xp_, Yp_ = N_['XP'], N_['YP']
    okd &= zero(dU0.subs(sd) - xp_*sp.diff(U0, x)) and zero(dU1.subs(sd) - xp_*sp.diff(U1, x)) and zero(dV.subs(sd) - Yp_*sp.diff(V0, Y)) and zero(dW.subs(sd) - Yp_*sp.diff(W0, Y))
check("Lemma 3.1 (3.2): the three shift relations as typeset, against explicit Legendre polynomials, k=0..5", ok)
check("Lemma 3.1 (3.3): the four derivative relations and alpha_k, beta_k as typeset, against explicit Legendre polynomials, k=0..5", okd)
sv = sp.solve([sp.Symbol('V1') - E['recV']], sp.Symbol('V1'))
w_in = sp.expand(E['recW'].subs(N_['VB'], E['recV']))
check("Lemma 3.1: entries of S_U, S_V, M_U, M_V as typeset", zero(sp.diff(E['recU'], N_['UA']) - lit(r"-\frac{k+1}{k+2}")) and zero(sp.diff(E['recU'], N_['UB']) - lit(r"\frac{(2k+3)x}{k+2}"))
      and zero(sp.diff(E['recV'], N_['VA']) - lit(r"-\frac{2k+1}{2k+2}")) and zero(sp.diff(E['recV'], N_['WA']) - lit(r"\frac{4k+3}{2k+2}"))
      and zero(sp.diff(w_in, N_['VA']) - lit(r"-\frac{(4k+5)(2k+1)Y}{(2k+2)(2k+3)}")) and zero(sp.diff(w_in, N_['WA']) - lit(r"\frac{(4k+5)(4k+3)Y-(2k+2)^2}{(2k+2)(2k+3)}"))
      and zero(sp.diff(sp.expand(dW), N_['WA']) - lit(r"\frac{Y'}{2Y}+\beta_kY")) and zero(sp.binomial(2*k + 2, k + 1)/sp.binomial(2*k, k) - lit(r"\frac{2(2k+1)}{k+1}")) is not None
      and lit(r"S=\frac{2(2k+1)z}{k+1}\;S_V\otimes S_U,\qquad M=\frac{kz'}{z}\,I_4+I_2\otimes M_U+M_V\otimes I_2", False) is None)
check("ratio C(2k+2,k+1)/C(2k,k) = 2(2k+1)/(k+1)", sp.simplify(sp.combsimp(sp.binomial(2*k + 2, k + 1)/sp.binomial(2*k, k)) - lit(r"\frac{2(2k+1)}{k+1}")) == 0)
bAG, cAG = load_cert('A_G'); bBG, cBG = load_cert('B_G'); bAS, cAS = load_cert('A_sat'); bBS, cBS = load_cert('B_sat')
check("Proposition 3.3: b_0, b_1, b_2 for curve A as typeset = certificate file cert_A_G.txt", all(zero(E['bAG%d' % j] - bAG[j]) for j in range(3)))
Qp = E['QB'].subs(Xs, p)
check("Proposition 3.3: Q = 64p^3+32p^2-12p+1", sp.expand(lit(r"Q=64p^3+32p^2-12p+1", False) or (lit(r"64p^3+32p^2-12p+1") - Qp)) == 0)
b0B = (lit(r"\frac{32\,n_0}{p(4p-1)^{2}(16p-1)Q^{3}}", False) or 32*E['nBG0']/(p*(4*p - 1)**2*(16*p - 1)*Qp**3))
b1B = (lit(r"b_1=\frac{n_1}{p^{2}(4p-1)^{2}(16p-1)Q^{2}}", False) or E['nBG1']/(p**2*(4*p - 1)**2*(16*p - 1)*Qp**2))
check("Proposition 3.3: b_0, b_1, b_2 for curve B as typeset = certificate file cert_B_G.txt", zero(b0B - bBG[0]) and zero(b1B - bBG[1]) and zero(E['bBG2'].subs(Qs, Qp) - bBG[2]))
s_ = sp.Symbol('s')
for nm, bb in (("A", [E['bAG0'], E['bAG1'], E['bAG2']]), ("B", [b0B, b1B, E['bBG2'].subs(Qs, Qp)])):
    vals = [sp.cancel(bb[j]*p**(3 - j)).subs(p, 0) for j in range(3)]
    check("local exponents (curve %s): p^(3-j) b_j at 0 equal 0, 1, 3 and s(s-1)(s-2)+3s(s-1)+s = s^3" % nm, vals == [0, 1, 3] and sp.expand(s_*(s_ - 1)*(s_ - 2) + 3*s_*(s_ - 1) + s_ - s_**3) == 0)
check("Proposition 3.4: b_0, b_1 for curve A as typeset = certificate file cert_A_sat.txt; regular at p=0", zero(E['bAS0'] - bAS[0]) and zero(E['bAS1'] - bAS[1]) and sp.denom(sp.cancel(E['bAS0'])).subs(p, 0) != 0)
dB = lit(r"(4p-1)^2(16p-1)\,Q^2\,(12288p^5-3072p^4+832p^3+96p^2-20p+1)").subs(Qs, Qp)
check("Proposition 3.4: curve B: denominators of b_0, b_1 divide the typeset polynomial; b_0(0) = -208, b_1(0) = 4",
      all(sp.Poly(sp.numer(sp.cancel(dB*bBS[j])), p) is not None and sp.denom(sp.cancel(dB*bBS[j])).is_number for j in range(2))
      and sp.cancel(bBS[0]).subs(p, 0) == lit(r"-208") and sp.cancel(bBS[1]).subs(p, 0) == 4 and lit(r"$b_0(0)=-208$, $b_1(0)=4$", False) is None)
# the initial terms in the proof of (S)
for nm, cv in (("A", A), ("B", B)):
    xs_, Ys_, zs_, A2 = cv['x'], cv['Y'], cv['z'], cv['A2']
    t1 = 2*zs_*xs_*(3*Ys_ - 1)/2
    om = sp.diff(A2, p)/(2*A2)
    F_ = 1 + t1; F1_ = t1
    f = cv['c0']*F_ + cv['c1']*p*(sp.diff(F_, p) - om*F_) - cv['den']*F1_
    ser = lambda e, o: sp.series(sp.cancel(e), p, 0, o).removeO()
    if nm == "A":
        facts = (ser(t1, 2) == lit(r"-2p") and ser(cv['c0'], 2) == lit(r"-10p") and cv['c1'].subs(p, 0) == 5 and cv['den'].subs(p, 0) == 10 and ser(om, 1) == 0
                 and lit(r"t_1=-2p+O(p^2)", False) is None and lit(r"f=-10p+5p\cdot(-2)-10\cdot(-2p)+O(p^2)=O(p^2)", False) is None)
    else:
        facts = (ser(t1, 2) == 0 and ser(xs_, 1) == 0 and ser(om, 1) == -4 and ser(cv['c0'], 2) == lit(r"-8p") and cv['c1'].subs(p, 0) == 2
                 and lit(r"\omega=-4+O(p)", False) is None and lit(r"f=-8p+2p\cdot4+O(p^2)=O(p^2)", False) is None)
    check("proof of (S_%s): the stated expansions, and f = O(p^2)" % nm, facts and ser(f, 2) == 0)
check("t_1 = 2 z x (3Y-1)/2 is C(2,1) z P_1(x) P_2(y)", sp.expand(sp.legendre(2, yy).subs(yy**2, Y) - (3*Y - 1)/2) == 0 and lit(r"t_1=2zx\cdot\frac12(3Y-1)", False) is None)
segA = [lit(r"\frac{4p}{(1+p)^2}"), lit(r"\frac{4p}{1+4p^2}"), lit(r"\frac{1-4p}{1+4p^2}")]
segB = [lit(r"\frac{(1-4p)^2}{(8p^2-4p+1)^2}"), lit(r"\frac{4p(1-4p)^2}{Q}").subs(Qs, Qp), lit(r"\frac{(1-4p)(1-16p)}{Q}").subs(Qs, Qp)]
check("(3.8): 1-x^2, 1-Y, 1+4z on curve A as typeset", zero(1 - A['x']**2 - segA[0]) and zero(1 - A['Y'] - segA[1]) and zero(1 + 4*A['z'] - segA[2]))
check("(3.9): 1-x^2, 1-Y, 1+4z on curve B as typeset", zero(1 - B['x']**2 - segB[0]) and zero(1 - B['Y'] - segB[1]) and zero(1 + 4*B['z'] - segB[2]))
check("Q - (1-12p+32p^2) = 64p^3 and 1-12p+32p^2 = (1-4p)(1-8p)", sp.expand(Qp - lit(r"1-12p+32p^2") - 64*p**3) == 0 and sp.expand(lit(r"1-12p+32p^2") - lit(r"(1-4p)(1-8p)")) == 0)

# ------------------------------------------------------------------ Section 4
print("== Section 4 (modular data)")
for N in (10, 6):
    L = LEVEL[N]; sfx = str(N)
    names = [('X', 'X'), ('G', 'G'), ('R', 'R'), ('e4', 'e4'), ('Nj', 'Nj'), ('Dj', 'Dj'), ('W', 'W')]
    check("level %d: X, G, R, e_4, N_j, D_j, W as typeset = data used by the scripts" % N, all(zero(E[nm + sfx] - L[key]) for nm, key in names))
    check("level %d: W = G X'(t)/X as typeset" % N, zero(E['W' + sfx] - E['G' + sfx]*sp.diff(E['X' + sfx], T)/E['X' + sfx]))
check("level 10: r_5, mu_5, Psi as typeset = data used by the scripts; Psi symmetric of degree 4 in each variable",
      zero(E['r5'] - R5) and zero(E['mu5'] - MU5) and sp.expand(E['Psi'] - PSI.subs({T: a, T1: b}, simultaneous=True)) == 0
      and sp.expand(E['Psi'] - E['Psi'].subs({a: b, b: a}, simultaneous=True)) == 0 and sp.Poly(E['Psi'], a).degree() == 4)
eta_pat = {10: r"t:=\frac{\eta(2\tau)\,\eta(10\tau)^3}{\eta(\tau)^3\,\eta(5\tau)}", 6: r"t:=\frac{\eta(2\tau)\,\eta(6\tau)^5}{\eta(\tau)^5\,\eta(3\tau)}"}
Z_pat = {10: r"Z:=\frac{-E_2(\tau)-2E_2(2\tau)+5E_2(5\tau)+10E_2(10\tau)}{12}", 6: r"Z:=\frac{E_2(\tau)-4E_2(2\tau)-3E_2(3\tau)+12E_2(6\tau)}{6}"}
def eta_exp(tex):
    m = re.match(r"t:=\\frac\{(.*)\}\{(.*)\}$", tex); out = {}
    for part, sgn in ((m.group(1), 1), (m.group(2), -1)):
        for d_, e_ in re.findall(r"\\eta\((\d*)\\tau\)(?:\^(\d+))?", part): out[int(d_ or 1)] = sgn*int(e_ or 1)
    return out
def Z_coef(tex):
    m = re.match(r"Z:=\\frac\{(.*)\}\{(\d+)\}$", tex); out = {}
    for sg, c_, d_ in re.findall(r"([+-]?)(\d*)E_2\((\d*)\\tau\)", m.group(1)): out[int(d_ or 1)] = sp.Rational((-1 if sg == '-' else 1)*int(c_ or 1), int(m.group(2)))
    return out
for N in (10, 6):
    lit(eta_pat[N], False); lit(Z_pat[N], False)
    check("level %d: eta quotient t and Eisenstein series Z as typeset = data used by the scripts" % N, eta_exp(eta_pat[N]) == LEVEL[N]['eta'] and Z_coef(Z_pat[N]) == LEVEL[N]['Zc'])
    r_ = LEVEL[N]['eta']
    s1 = sum(d_*e_ for d_, e_ in r_.items()); s2 = sum((N//d_)*e_ for d_, e_ in r_.items()); pr = sp.prod([sp.Integer(d_)**e_ for d_, e_ in r_.items()])
    check("level %d: Lemma 4.1 numbers: sum delta r = 24, sum (N/delta) r = -24, product = %s^2" % (N, 20 if N == 10 else 72), s1 == 24 and s2 == -24 and pr == (400 if N == 10 else 5184)
          and lit(r"$2\cdot10^3/5=20^2$, resp.\ $2\cdot6^5/3=72^2$", False) is None and lit(r"(the value is $-24$ in both cases)", False) is None)
deg = lambda P: sp.Poly(sp.expand(P), T).degree()
def bounds(N):
    mu = LEVEL[N]['index']; sfx = str(N)
    nd = lambda e: sp.fraction(sp.together(e))
    Ps = [max(deg(nd(E['G' + sfx])[0]), deg(nd(E['G' + sfx])[1]) + 1), max(map(deg, nd(E['R' + sfx]))), max(map(deg, nd(E['e4' + sfx]))), max(deg(E['Nj' + sfx]), deg(E['Dj' + sfx]) + 1)]
    ws = [2, 4, 4, 12]
    if N == 10: Ps.append(max(map(deg, nd(E['r5'])))); ws.append(2)
    return Ps, [sp.Rational(w_*mu, 12) + P_ for w_, P_ in zip(ws, Ps)]
P10, B10 = bounds(10); P6, B6 = bounds(6)
row = lambda head, vals: head + "& " + " & ".join("$%s$" % v_ for v_ in vals)
rows = [row("$N=10$: $P$", P10), row("$N=10$: bound", B10), row("$N=6$: $P$", P6) + " & --", row("$N=6$: bound", B6) + " & --"]
for r_ in rows: lit(r_, False)
check("Proposition 4.3: the table of pole orders P and valence bounds as typeset = recomputed from the typeset rational functions", all(r_ in SRC for r_ in rows), "N=10: P=%s bounds=%s; N=6: P=%s bounds=%s" % (P10, B10, P6, B6))
check("Lemma 4.5: mu_5 = t(1/5)(t - t(1/2))/(t - t(1/5)) with t(1/5) = -1/4, t(1/2) = -1/5; involution; X o mu_5 = X; N_j nonzero at -1/4, -1/5",
      zero(lit(r"-\frac14")*(T - lit(r"-\frac15"))/(T - lit(r"-\frac14")) - E['mu5']) and zero(E['mu5'].subs(T, E['mu5']) - T) and zero(E['X10'].subs(T, E['mu5']) - E['X10'])
      and E['Nj10'].subs(T, sp.Rational(-1, 4)) != 0 and E['Nj10'].subs(T, sp.Rational(-1, 5)) != 0 and deg(E['Nj10']) == 18 and deg(T*E['Dj10']) == 8)

# ------------------------------------------------------------------ Section 5
print("== Section 5 (CM evaluations)")
check("(a),(b): factorisations of N_j - 1728 t D_j as typeset", sp.expand(E['fac10'] - (E['Nj10'] - 1728*T*E['Dj10'])) == 0 and sp.expand(E['fac6'] - (E['Nj6'] - 1728*T*E['Dj6'])) == 0)
half = sp.Rational(1, 2)
for tag, N, t0, X0_, W0_, R0_, lam_, rho_, quad in (("a", 10, E['t0a'], E['X0a'], E['W0a'], E['R0a'], E['lama'], E['rhoa'], lit(r"100t^2+30t+1")),
                                                  ("b", 6, E['t0b'], E['X0b'], E['W0b'], E['R0b'], E['lamb'], E['rhob'], lit(r"216t^2+36t+1"))):
    sfx = str(N); ev = lambda nm: sp.radsimp(sp.simplify(E[nm + sfx].subs(T, t0)))
    check("(%s) level %d: t_0 as typeset is a root of %s; X_0, W_0, R_0, lambda = -R_0/W_0, 1/(2 y_0 W_0) as typeset" % (tag, N, quad),
          sp.expand(quad.subs(T, t0)) == 0 and same(ev('X'), X0_) and same(ev('W'), W0_) and same(ev('R'), R0_) and same(-R0_/W0_, lam_) and same(1/(2*half*W0_), rho_))
check("Theorem 5.1 (a),(b),(c) as typeset: lambda and right-hand sides",
      lit(r"\tfrac13H_A(-\tfrac1{20})=\dfrac{5}{6\pi}", False) is None and E['lama'] == lit(r"\tfrac13") and same(E['rhoa']/sp.pi, lit(r"\dfrac{5}{6\pi}")) and same(3*E["rhoa"]/sp.pi, lit(r"\frac{5}{2\pi}"))
      and lit(r"\dfrac{3-\sqrt3}{6}\,H_B(X_0)=\dfrac{3+\sqrt3}{3\pi}", False) is None and same(E['lamb'], lit(r"\dfrac{3-\sqrt3}{6}")) and same(E['rhob']/sp.pi, lit(r"\dfrac{3+\sqrt3}{3\pi}"))
      and lit(r"\tfrac25H_A(-\tfrac19)=\dfrac{3\sqrt3}{5\pi}", False) is None and E['lamc'] == lit(r"\tfrac25") and same(E['rhoc']/sp.pi, lit(r"\dfrac{3\sqrt3}{5\pi}"))
      and lit(r"\frac{5}{2\pi}") == sp.Rational(5, 2)/sp.pi and E['X0a'] == lit(r"-\tfrac1{20}") and E['X0c'] == lit(r"-\tfrac19"))
# (c)
tau0 = (5 + sp.I*sp.sqrt(15))/10; tau1 = sp.simplify((tau0 + 1)/3)
mob = lambda g, tau: sp.simplify((g[0]*tau + g[1])/(g[2]*tau + g[3]))
check("(5.2): tau_1 = 1/2 + i sqrt15/30, W_5 tau_1 = tau_0, tau_1 = gamma(5 tau_0 - 2), (2(5 tau_0 - 2) - 1)^2 = -15",
      sp.simplify(tau1 - half - sp.I*sp.sqrt(15)/30) == 0 and sp.simplify(mob((5, -3, 10, -5), tau1) - tau0) == 0 and sp.simplify(mob((1, -1, 2, -1), 5*tau0 - 2) - tau1) == 0
      and sp.expand((2*(5*tau0 - 2) - 1)**2) == -15)
num = sp.fraction(sp.cancel(E['Psi'].subs({a: E['mu5'], b: T}, simultaneous=True)))[0]
check("(c) Step 1: numerator of Psi(mu_5(t), t) as typeset (up to a non-zero constant)", sp.cancel(num/E['facPsi']).is_number and sp.cancel(num/E['facPsi']) != 0)
bc, ac = E['bc'], E['ac']
at = lambda e: sp.radsimp(sp.simplify(e.subs({a: ac, b: bc}, simultaneous=True)))
atT = lambda e, v_: sp.radsimp(sp.simplify(e.subs(T, v_)))
check("(5.3): b is a root of 80t^2+20t+1 and a = mu_5(b)", sp.expand(lit(r"80t^2+20t+1").subs(T, bc)) == 0 and same(atT(E['mu5'], bc), ac))
check("(5.4): X_0 = -1/9, W_0 = 5 sqrt5/9, R_0 = 2/9 - sqrt5/3 as typeset", same(atT(E['X10'], bc), E['X0c']) and same(atT(E['W10'], bc), E['W0c']) and same(atT(E['R10'], bc), E['R0c']))
Pa, Pb = sp.diff(E['Psi'], a), sp.diff(E['Psi'], b)
sg = -Pb/Pa; sgb = sp.diff(sg, b) + sp.diff(sg, a)*sg
check("Step 3: Psi(a,b) = 0, Psi_a, da/db, d^2a/db^2 as typeset", at(E['Psi']) == 0 and same(at(Pa), E['Psia']) and same(at(sg), E['dadb']) and same(at(sgb), E['d2adb2']))
G10 = E['G10']; Gp = sp.diff(G10, T)
check("Step 3: G(a), G(b), R(a), r_5(b) as typeset", same(atT(G10, ac), E['Ga']) and same(atT(G10, bc), E['Gb']) and same(atT(E['R10'], ac), E['Ra']) and same(atT(E['r5'], bc), E['r5b']))
m_typeset = sp.radsimp(sp.simplify(E['Ga']/(3*E['Gb']*E['dadb'])))
dlogm = sp.radsimp(sp.simplify(atT(Gp/G10, ac)*E['dadb'] - atT(Gp/G10, bc) - E['d2adb2']/E['dadb']))
check("Step 3: m = G(a)/(3 G(b) da/db) = 1/3 and d log m/db as typeset (from the typeset values)", same(m_typeset, E['mc']) and same(dlogm, E['dlogm']))
kap = sp.radsimp(sp.simplify(3*E['Gb']*E['dlogm'] - 3*E['R0c'] + E['Ra']/E['mc'] - E['r5b']/2))
check("Step 3: kappa from (5.7) and the typeset values = (2 sqrt5 - 4)/3 as typeset", same(kap, E['kappa']))
y0 = lit(r"\frac{\sqrt{15}}{10}")
check("Step 3: lambda = -(kappa/6 + R_0)/W_0 = 2/5 and 1/(2 y_0 W_0) = 3 sqrt3/5 as typeset", same(-(E['kappa']/6 + E['R0c'])/E['W0c'], E['lamc']) and same(1/(2*y0*E['W0c']), E['rhoc']))
# numerical values quoted in the text
mp.mp.dps = 30
def E2n(q): return 1 - 24*mp.nsum(lambda m_: m_*q**m_/(1 - q**m_), [1, mp.inf])
Z10n = lambda q: (-E2n(q) - 2*E2n(q**2) + 5*E2n(q**5) + 10*E2n(q**10))/12
Z6n = lambda q: (E2n(q) - 4*E2n(q**2) - 3*E2n(q**3) + 12*E2n(q**6))/6
qa = -mp.exp(-mp.pi); qc = -mp.exp(-mp.pi*mp.sqrt(15)/5); qd = -mp.exp(-mp.pi*mp.sqrt(15)/15)
vals = [Z10n(qa), Z6n(qa), Z10n(qc), Z10n(qd)]
check("quoted numerical values Z = 0.9316..., 1.1807..., 0.8976..., 2.6929...", [mp.nstr(mp.floor(v_*10**4)/10**4, 5) for v_ in vals] == ['0.9316', '1.1807', '0.8976', '2.6929']
      and all(lit(s__, False) is None for s__ in (r"0.9316\ldots", r"1.1807\ldots", r"0.8976\ldots", r"2.6929\ldots")), [mp.nstr(v_, 8) for v_ in vals])
out_path = os.path.join(HERE, "verify", "output.txt")
check("Lemma 5.2: quoted enclosure bounds occur in the source", all(lit(s__, False) is None for s__ in (r"-0.1113<X(\tfrac12+iy)<0.0001", r"-0.0501<X(\tfrac12+iy)<0.0001", r"-0.0001<X(\tfrac12+iy)<0.0336")))

# ------------------------------------------------------------------ Section 6
print("== Section 6 (assembly)")
Hs, tHs = sp.symbols('H thH')
def assemble(cv, val, a1, a0):
    rt = sp.sqrt(sp.radsimp(sp.simplify(cv['A2'].subs(p, val))))
    c0, c1, c2 = [sp.radsimp(sp.simplify(cv[q].subs(p, val))) for q in ('c0', 'c1', 'den')]
    cT = sp.radsimp(sp.simplify(a1*c1/c2)); cH = sp.radsimp(sp.simplify(a0 + a1*c0/c2))
    return rt, c0, c1, c2, cT, cH
rt, c0, c1, c2, cT, cH = assemble(A, sp.Rational(1, 20), 16, 3)
check("(X3): sqrt(1+4 eps^2), c_0, c_1, c_2, the coefficients 172/25 and 172/75 as typeset", rt == lit(r"\frac{\sqrt{101}}{10}") and (c0, c1, c2) == (lit(r"-\frac{53}{100}"), lit(r"\frac{129}{25}"), 12)
      and cT == lit(r"\frac{172}{25}") and cH == lit(r"\frac{172}{75}") and lit(r"c_0=-\frac{53}{100}$, $c_1=\frac{129}{25}$, $c_2=12$", False) is None)
check("(X3): multiplier and final value as typeset", same(rt*cT, E['multX3']) and same(cH, E['lama']*cT) and same(E['multX3']*E['rhoa']/sp.pi, E['rhsX3']) and same(lit(r"\frac{86\sqrt{101}}{125}\cdot\frac{5}{6\pi}"), E['rhsX3']))
rt, c0, c1, c2, cT, cH = assemble(A, sp.Rational(1, 9), 585, 136)
check("(X2): sqrt(1+4 eps^2), c_0, c_1, c_2, the coefficients 425/2 and 85 as typeset", rt == lit(r"\frac{\sqrt{85}}{9}") and (c0, c1, c2) == (lit(r"-\frac{34}{27}"), lit(r"\frac{425}{81}"), lit(r"\frac{130}{9}"))
      and cT == lit(r"\frac{425}{2}") and cH == 85 and lit(r"\frac{425}{2}\,\theta H+85\,H", False) is None)
check("(X2): multiplier and final value as typeset", same(rt*cT, E['multX2']) and same(cH, E['lamc']*cT) and same(E['multX2']*E['rhoc']/sp.pi, E['rhsX2']) and same(lit(r"\frac{425\sqrt{85}}{18}\cdot\frac{3\sqrt3}{5\pi}"), E['rhsX2']))
rt, c0, c1, c2, cT, cH = assemble(B, X0, 24, 5)
five = lit(r"(5+4\sqrt3)")
check("(X1): Q/(1-4X_0) as typeset; 24 F_1 + 5 F = sqrt(.)(5+4 sqrt3)(theta H + lambda H)", same(rt**2, E['A2X1']) and same(cT, five) and same(cH, E['lamb']*cT))
val = sp.sqrt(E['A2X1'])*five*E['rhob']/sp.pi
check("(X1): final value: square equals 38(120+73 sqrt3)/(36 pi^2), positive", same(val**2, E['rhsX1']**2) and sp.N(val) > 0 and sp.N(E['rhsX1']) > 0
      and same(five**2, lit(r"73+40\sqrt3")) and same(lit(r"(3+\sqrt3)^2"), 6*lit(r"(2+\sqrt3)")) and same(lit(r"(2\sqrt3-3)(2+\sqrt3)"), sp.sqrt(3))
      and same(lit(r"\frac{19(2\sqrt3-3)(73+40\sqrt3)(2+\sqrt3)}{18\pi^2}"), val**2) and same(lit(r"\frac{19\sqrt3\,(73+40\sqrt3)}{18\pi^2}"), val**2) and same(lit(r"\frac{38(120+73\sqrt3)}{36\pi^2}"), val**2))
# introduction: equivalent classical series
check("(1.2), (1.3) as typeset: 5/(2 pi), lambda = (3-sqrt3)/6, argument (2-sqrt3)/8, value (3+sqrt3)/(3 pi)",
      lit(r"\frac{3n+1}{(-20)^n}=\frac{5}{2\pi}", False) is None and same(lit(r"\frac{3-\sqrt3}{6}"), E['lamb']) and same(lit(r"\frac{2-\sqrt3}{8}"), E['X0b']) and same(lit(r"\frac{3+\sqrt3}{3\pi}"), E['rhob']/sp.pi))
finish("paper_check.py")
