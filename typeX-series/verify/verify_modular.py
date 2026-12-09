#!/usr/bin/env python3
"""
verify_modular.py -- the modular input of Section 4 of the paper (levels 10 and 6).

For N = 10 and N = 6 this script
  * checks Newman's conditions for the eta quotient t and computes its orders at all cusps of Gamma_0(N)
    by Ligozat's formula: div(t) = (oo) - (0), so t is a Hauptmodul with its pole at the cusp 0;
  * checks that Z = sum c_d E_2(d tau) has sum c_d/d = 0 (holomorphic weight 2);
  * PROVES the identities (4.7)-(4.10) [and (4.11), (4.12) at level 10]: each is of the form "Phi = 0" where Phi is
    holomorphic on the upper half plane, of weight w on Gamma_0(N), holomorphic at every cusp except 0, with a
    pole of order <= P at the cusp 0.  By the valence formula such a Phi vanishes identically as soon as
    ord_oo(Phi) > w*index/12 + P (Lemma 4.2).  The script prints the bound and checks that the exact
    q-expansion vanishes to O(q^NQ), NQ = 150, far beyond every bound (the largest is 36);
  * the modular equation Psi(t(tau), t(3tau)) = 0 of level 10 is a function on X_0(30) with at most 32 poles,
    so it vanishes identically as soon as its q-expansion vanishes beyond q^32;
  * derives symbolically that Z, as a function of X, is annihilated by the classical third-order operator
    (Proposition 4.4), using only (4.7)-(4.9) and Ramanujan's q dE_2/dq = (E_2^2 - E_4)/12;
  * derives the action of the Atkin-Lehner involution W_5 on t (Lemma 4.5) from the j-formula.
Requires: sympy, python-flint.  Exit status is nonzero on any failure.
"""
from fractions import Fraction
from math import gcd
import sympy as sp
from flint import fmpq
from common import check, finish, PS, ps_eval, LEVEL, R5, PSI, MU5, T, T1, H_coeffs

NQ = 150
PS.N = NQ
q = PS([0, 1])

def euler(d):
    """prod_{n>=1} (1 - q^(d n)) by the pentagonal number theorem."""
    c = [0]*NQ; m = 0
    while True:
        done = True
        for kk in {m, -m}:
            e = d*kk*(3*kk - 1)//2
            if e < NQ:
                c[e] += (-1)**abs(kk); done = False
        if done: break
        m += 1
    return PS(c)
def sig(n, a): return sum(d**a for d in range(1, n + 1) if n % d == 0)
E2 = PS([1] + [-24*sig(n, 1) for n in range(1, NQ)])
E4 = PS([1] + [240*sig(n, 3) for n in range(1, NQ)])
E6 = PS([1] + [-504*sig(n, 5) for n in range(1, NQ)])
Delta = q*euler(1)**24
check("sanity: q dE2/dq = (E2^2 - E4)/12 and E4^3 - E6^2 = 1728 Delta to O(q^%d)" % NQ,
      (E2.theta() - (E2*E2 - E4)/12).val() is None and (E4**3 - E6**2 - 1728*Delta).val() is None)

def index(N):
    r = Fraction(N)
    for pp in sp.primefactors(N): r *= Fraction(pp + 1, pp)
    return int(r)

def ligozat(N, r):
    """Orders (in the local uniformiser) of prod eta(delta tau)^r_delta at the cusps 1/d, d | N, and the cusp widths."""
    out = {}
    for d in sp.divisors(N):
        o = Fraction(N, 24)*sum(Fraction(gcd(d, dl)**2*x, gcd(d, N//d)*d*dl) for dl, x in r.items())
        out[d] = (o, N//gcd(d*d, N))
    return out

def run(N):
    L = LEVEL[N]; mu = L['index']; r = L['eta']; tag = "level %d: " % N
    check(tag + "index of Gamma_0(%d) is %d" % (N, mu), index(N) == mu)
    # Newman's conditions
    pr = Fraction(1)
    for d, x in r.items(): pr *= Fraction(d)**x
    newman = (sum(r.values()) == 0 and sum(d*x for d, x in r.items()) % 24 == 0 and sum((N//d)*x for d, x in r.items()) % 24 == 0
              and sp.sqrt(sp.Rational(pr.numerator, pr.denominator)).is_rational)
    check(tag + "Newman's conditions for the eta quotient t (weight 0, trivial character on Gamma_0(%d))" % N, newman)
    lig = ligozat(N, r)
    ncusps = sum(sp.totient(gcd(d, N//d)) for d in sp.divisors(N))
    check(tag + "cusps of Gamma_0(%d): %d cusps 1/d (d | %d), widths sum to the index" % (N, ncusps, N),
          ncusps == len(lig) and sum(w for o, w in lig.values()) == mu, "widths " + str({("1/%d" % d): w for d, (o, w) in lig.items()}))
    check(tag + "Ligozat: ord t = +1 at oo (=1/%d), -1 at 0 (=1/1), 0 at the other cusps  => t is a Hauptmodul" % N,
          lig[N][0] == 1 and lig[1][0] == -1 and all(o == 0 for d, (o, w) in lig.items() if d not in (1, N)),
          str({("1/%d" % d): str(o) for d, (o, w) in lig.items()}))
    check(tag + "Z = sum c_d E2(d tau): sum c_d/d = 0 and sum c_d = 1", sum(Fraction(int(c.p), int(c.q))/d for d, c in L['Zc'].items()) == 0 and sum(L['Zc'].values()) == 1)
    s = PS([1])
    for d, x in r.items(): s = s*euler(d)**x
    t = s.shift(sum(d*x for d, x in r.items())//24)
    Z = PS([0])
    for d, c in L['Zc'].items(): Z = Z + E2.dil(d)*fmpq(int(c.p), int(c.q))
    ev = lambda expr: ps_eval(expr, T, t)
    def identity(label, form, weight, pole):
        v = form.val(); bound = Fraction(weight*mu, 12) + pole
        check(tag + label, v is None and bound < NQ - 1,
              "weight %d, pole order at cusp 0 <= %d: need ord_oo > %s; q-expansion is 0 to O(q^%d)" % (weight, pole, bound, NQ) if v is None else "NONZERO coefficient of q^%d" % v)
    deg = lambda P: sp.degree(P, T)
    G, R, e4, Nj, Dj, X, W = [L[n] for n in ('G', 'R', 'e4', 'Nj', 'Dj', 'X', 'W')]
    gn, gd = sp.fraction(sp.together(G)); rn, rd = sp.fraction(sp.together(R)); en, ed = sp.fraction(sp.together(e4))
    identity("(4.7)  theta_q t = Z G(t)", t.theta()*ev(gd) - Z*ev(gn), 2, max(deg(gn), deg(gd) + 1))
    identity("(4.8)  theta_q Z = E2 Z/6 + Z^2 R(t)", (Z.theta() - E2*Z/6)*ev(rd) - Z*Z*ev(rn), 4, max(deg(rn), deg(rd)))
    identity("(4.9)  E4 = Z^2 e4(t)", E4*ev(ed) - Z*Z*ev(en), 4, max(deg(en), deg(ed)))
    identity("(4.10)  j = Nj(t)/(t Dj(t))   [as Delta Nj(t) = E4^3 t Dj(t)]", Delta*ev(Nj) - E4**3*t*ev(Dj), 12, max(deg(sp.expand(Nj)), deg(sp.expand(Dj)) + 1))
    check(tag + "W(t) = G(t) X'(t)/X(t)  (so theta_q X = X Z W)", sp.cancel(G*sp.diff(X, T)/X - W) == 0)
    # Z as a function of X satisfies the classical operator: derivation D = theta_q on Q(t)[Z,E]
    Zs, Es = sp.symbols('Z E')
    D = lambda f: sp.diff(f, T)*Zs*G + sp.diff(f, Zs)*(Es*Zs/6 + Zs**2*R) + sp.diff(f, Es)*(Es**2 - Zs**2*e4)/12
    thX = lambda f: sp.cancel(D(f)/(Zs*W))
    f0 = Zs; f1 = thX(f0); f2 = thX(f1); f3 = thX(f2)
    from common import curve
    ode = curve(L['curve'])['ode']
    check(tag + "Proposition 4.4(ii): the classical operator annihilates Z as a function of X (exact, in Q(t)[Z,E2])", sp.cancel(ode(X, f0, f1, f2, f3)) == 0)
    check(tag + "Proposition 4.4(iii): theta_X Z = (E2/6 + Z R)/W", sp.cancel(f1 - (Es/6 + Zs*R)/W) == 0)
    Xs = ev(X)
    Hc = PS(H_coeffs(L['curve'], NQ))
    check(tag + "X = %s q + O(q^2);  q-expansion cross-check  Z = H(X) to O(q^%d)" % (Xs.co()[1], NQ), abs(Xs.co()[1]) == 1 and Xs.co()[0] == 0 and (Z - Hc.comp(Xs)).val() is None)
    return t, Z

print("verify_modular.py: modular identities with valence bounds (q-expansions to O(q^%d))" % NQ)
t10, Z10 = run(10)
# ---- level 10 extras
mu = 18
f = (5*E2.dil(5) - E2)*ps_eval(sp.denom(sp.together(R5)), T, t10) - Z10*ps_eval(sp.numer(sp.together(R5)), T, t10)
check("level 10: (4.11)  5 E2(5 tau) - E2(tau) = Z r5(t)", f.val() is None,
      "weight 2, pole order at cusp 0 <= 2: need ord_oo > %s; q-expansion is 0 to O(q^%d)" % (Fraction(2*mu, 12) + 2, NQ))
t3 = t10.dil(3); tp = [t10**i for i in range(5)]; t3p = [t3**i for i in range(5)]
acc = PS([0])
for (i, j), c in sp.Poly(PSI, T, T1).terms(): acc = acc + tp[i]*t3p[j]*int(c)
check("level 10: (4.12)  Psi(t(tau), t(3 tau)) = 0", acc.val() is None and index(30)//18 == 4 and sp.Poly(PSI, T).degree() == 4 and sp.Poly(PSI, T1).degree() == 4,
      "function on X_0(30), [Gamma_0(10):Gamma_0(30)] = 4, bidegree (4,4): at most 4*4+4*4 = 32 poles; q-expansion is 0 to O(q^%d)" % NQ)
check("level 10: Psi is symmetric", sp.expand(PSI - PSI.subs({T: T1, T1: T}, simultaneous=True)) == 0)
# ---- W_5 (Lemma 4.5)
L = LEVEL[10]
Nj1 = sp.Poly(800000*T**6 + 800000*T**5 + 320000*T**4 + 64000*T**3 + 6400*T**2 + 260*T + 1, T)
check("level 10: j = Nj/(t (4t+1)^2 (5t+1)^5), deg Nj = 18: poles of orders 1, 10, 2, 5 at t = 0, oo, -1/4, -1/5 (Nj nonzero at -1/4, -1/5)",
      sp.expand(L['Nj'] - Nj1.as_expr()**3) == 0 and Nj1.eval(sp.Rational(-1, 4)) != 0 and Nj1.eval(sp.Rational(-1, 5)) != 0
      and sp.expand(L['Dj'] - (4*T + 1)**2*(5*T + 1)**5) == 0 and sp.Poly(sp.expand(L['Nj']), T).degree() - (sp.Poly(sp.expand(L['Dj']), T).degree() + 1) == 10)
# W5 = [[5,-3],[10,-5]]: W5(oo) = 1/2, W5(0) = 3/5 ~ 1/5;  t o W5 = t(1/5) (t - t(1/2)) / (t - t(1/5)) with t(1/5) = -1/4, t(1/2) = -1/5
t15 = sp.Rational(-1, 4); t12 = sp.Rational(-1, 5)
check("level 10: Lemma 4.5  t o W_5 = t(1/5)(t - t(1/2))/(t - t(1/5)) = -(5t+1)/(5(4t+1)), an involution preserving X",
      sp.cancel(t15*(T - t12)/(T - t15) - MU5) == 0 and sp.cancel(MU5.subs(T, MU5) - T) == 0 and sp.cancel(L['X'].subs(T, MU5) - L['X']) == 0)
W5 = sp.Matrix([[5, -3], [10, -5]])
check("level 10: W_5 = [[5,-3],[10,-5]] has determinant 5 and W_5^2 = -5*Id (a scalar matrix)", W5.det() == 5 and W5*W5 == -5*sp.eye(2))
run(6)
finish("verify_modular.py")
