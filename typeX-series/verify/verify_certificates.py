#!/usr/bin/env python3
"""
verify_certificates.py -- fully symbolic verification of the creative-telescoping proofs of
Theorems 2.3 and 2.4 (identities (T_A), (S_A), (T_B), (S_B)) of the paper.

Usage:  python3 verify_certificates.py [A|B]        (default: both curves)

For each curve this script
  1. builds the shift matrix S(k,p) and the derivative matrix M(k,p) of Lemma 3.1 from the Legendre
     three-term recurrence and derivative formula, and validates them against explicit Legendre
     polynomials for k = 0..3;
  2. reads the certificates from ../certificates/cert_<curve>_{G,sat}.txt and proves the certificate identity
         sum_j b_j(p) l_j(k,p)  =  c(k+1,p) S(k,p) - c(k,p)
     EXACTLY as an identity of rational functions in Q(k,p) (numerator expanded to the zero polynomial;
     no sampling);
  3. checks every side condition used in Section 3 of the paper: c is a polynomial of degree <= 3 in k, pole order of c
     at p = 0, no poles of S at integers k >= 0, boundary term c(0).e_0 = 0, indicial polynomial s^3 of the
     third-order telescoper, the telescoper annihilates sqrt(A2)*H(u(p)) modulo the classical operator,
     regularity of the second-order telescoper at p = 0 and f = O(p^2);
  4. independently confirms (T) and (S) as formal power series to O(p^60) in exact rational arithmetic.

Expected runtime (sympy, one core): curve A about 1-2 minutes, curve B about 5-10 minutes.
Requires: sympy, python-flint.  Exit status is nonzero on any failure.
"""
import sys
import time
import sympy as sp
from common import check, finish, curve, load_cert, H_coeffs, PS, k, p

T0 = time.time()
def el(): return "%.0fs" % (time.time() - T0)

def zero(expr):
    """Exact zero test in Q(k,p): the numerator, fully expanded, is the zero polynomial."""
    n, _ = sp.fraction(sp.together(expr))
    return sp.Poly(sp.expand(n), k, p).is_zero

def matrices(x, Y, z):
    """M(k,p), S(k,p) with  d/dp e_k = M e_k  and  e_{k+1} = S e_k  for the column vector
       e_k = C(2k,k) z^k (U V, U1 V, U W, U1 W),  U=P_k(x), U1=P_{k+1}(x), V=P_{2k}(y), W=y P_{2k+1}(y), Y=y^2."""
    xp, Yp, zp = [sp.diff(f, p) for f in (x, Y, z)]
    al = xp*(k + 1)/(x**2 - 1)            # U' = al (U1 - x U),  U1' = al (x U1 - U)
    be = Yp*(2*k + 1)/(2*Y*(Y - 1))       # V' = be (W - Y V),   W' = g W + be Y (W - V)
    g = Yp/(2*Y)
    dU = {0: {0: -al*x, 1: al}, 1: {0: -al, 1: al*x}}
    dV = {0: {0: -be*Y, 1: be}, 1: {0: -be*Y, 1: g + be*Y}}
    idx = lambda iu, iv: iu + 2*iv
    M = sp.zeros(4, 4)
    for iu in (0, 1):
        for iv in (0, 1):
            r = idx(iu, iv)
            M[r, r] += k*zp/z
            for ju, cf in dU[iu].items(): M[r, idx(ju, iv)] += cf
            for jv, cf in dV[iv].items(): M[r, idx(iu, jv)] += cf
    sU = {0: {1: sp.Integer(1)}, 1: {0: -(k + 1)/(k + 2), 1: (2*k + 3)*x/(k + 2)}}
    v1 = {0: -(2*k + 1)/(2*k + 2), 1: (4*k + 3)/(2*k + 2)}
    w1 = {0: (4*k + 5)*Y*v1[0]/(2*k + 3), 1: ((4*k + 5)*Y*v1[1] - (2*k + 2))/(2*k + 3)}
    sV = {0: v1, 1: w1}
    S = sp.zeros(4, 4)
    fac = 2*(2*k + 1)*z/(k + 1)           # C(2k+2,k+1) z^{k+1} / (C(2k,k) z^k)
    for iu in (0, 1):
        for iv in (0, 1):
            for ju, a in sU[iu].items():
                for jv, b in sV[iv].items():
                    S[idx(iu, iv), idx(ju, jv)] += fac*a*b
    return M.applyfunc(sp.cancel), S.applyfunc(sp.cancel)

def Dr(r, M):
    """(r.e_k)' = (Dr).e_k for a row vector r(k,p)."""
    return (r.diff(p) + r*M).applyfunc(sp.cancel)

def ebasis(kk, x, Y, z):
    """e_k for an explicit integer k, from sympy's Legendre polynomials."""
    yy = sp.Symbol('yy')
    def inY(P):
        return sum(cf*Y**(i//2) for (i,), cf in sp.Poly(P, yy).terms())
    U = sp.legendre(kk, x); U1 = sp.legendre(kk + 1, x)
    V = inY(sp.legendre(2*kk, yy)); W = inY(sp.expand(yy*sp.legendre(2*kk + 1, yy)))
    return sp.binomial(2*kk, kk)*z**kk*sp.Matrix([U*V, U1*V, U*W, U1*W])

def kfree(expr):
    return k not in sp.denom(sp.together(expr)).free_symbols

def pole_order_at_0(expr):
    d = sp.Poly(sp.denom(sp.cancel(sp.together(expr))), p)
    m = 0
    while d.eval(0) == 0:
        d = sp.Poly(sp.cancel(d.as_expr()/p), p); m += 1
    return m

def run(which):
    cv = curve(which)
    x, Y, z, A2, u, c0, c1, den, ode = [cv[n] for n in ('x', 'Y', 'z', 'A2', 'u', 'c0', 'c1', 'den', 'ode')]
    tag = "curve %s: " % which
    M, S = matrices(x, Y, z)
    okS = okM = True
    for kk in range(4):
        e0 = ebasis(kk, x, Y, z); e1 = ebasis(kk + 1, x, Y, z)
        okS &= all(zero(v) for v in (S.subs(k, kk)*e0 - e1))
        okM &= all(zero(v) for v in (M.subs(k, kk)*e0 - e0.diff(p)))
    check(tag + "Lemma 3.1: e_{k+1} = S(k) e_k for explicit Legendre polynomials, k=0..3", okS, el())
    check(tag + "Lemma 3.1: d/dp e_k = M(k) e_k for explicit Legendre polynomials, k=0..3", okM, el())
    Sden = sp.factor(sp.lcm([sp.denom(sp.together(v)) for v in S]))
    kroots = sp.roots(sp.Poly(sp.prod([f for f, m in sp.factor_list(Sden)[1] if k in f.free_symbols]), k))
    check(tag + "S(k,p) has no pole at any integer k >= 0", all(not (r.is_integer and r >= 0) for r in kroots), "denominator %s" % Sden)
    check(tag + "M(k,p) is polynomial in k", all(kfree(v) for v in M))
    check(tag + "e_k = O(p^k): z(0)=0 and x, Y regular at p=0", z.subs(p, 0) == 0 and sp.denom(sp.together(x)).subs(p, 0) != 0 and sp.denom(sp.together(Y)).subs(p, 0) != 0,
          "x(0)=%s, Y(0)=%s, z=%s p+..." % (x.subs(p, 0), Y.subs(p, 0), sp.diff(z, p).subs(p, 0)))
    r0 = sp.Matrix([[1, 0, 0, 0]])
    E0 = ebasis(0, x, Y, z)

    # ------------------------------------------------------------------ (T): third-order telescoper
    b, c = load_cert(which + '_G'); c = sp.Matrix([c])
    check(tag + "(T) certificate file: 4 telescoper coefficients, b_3 = 1", len(b) == 4 and b[3] == 1)
    ls = [r0]
    for j in range(3): ls.append(Dr(ls[-1], M))
    lhs = sum((b[j]*ls[j] for j in range(4)), sp.zeros(1, 4))
    res = c.subs(k, k + 1)*S - c - lhs
    check(tag + "(T) certificate identity  sum_j b_j l_j = c(k+1) S(k) - c(k)  exactly in Q(k,p)", all(zero(v) for v in res), el())
    check(tag + "(T) c(k,p) is a polynomial in k of degree <= 3", all(kfree(v) for v in c) and all(sp.Poly(sp.numer(sp.together(v)), k).degree() <= 3 for v in c))
    check(tag + "(T) pole order of c at p=0 is <= 3 (so c(K).e_K = O(p^(K-3)))", max(pole_order_at_0(v) for v in c) <= 3, "order %d" % max(pole_order_at_0(v) for v in c))
    check(tag + "(T) boundary term c(0).e_0 = 0", zero((c.subs(k, 0)*E0)[0]))
    ok = True
    for kk in range(4):
        tk = ebasis(kk, x, Y, z)[0]
        Lt = sum(b[j]*sp.diff(tk, p, j) for j in range(4))
        Rt = (c.subs(k, kk + 1)*ebasis(kk + 1, x, Y, z))[0] - (c.subs(k, kk)*ebasis(kk, x, Y, z))[0]
        ok &= zero(Lt - Rt)
    check(tag + "(T) direct check  L t_k = c(k+1).e_{k+1} - c(k).e_k  with explicit t_k, k=0..3", ok, el())
    s = sp.Symbol('s')
    Bc = [sp.cancel(b[j]*p**(3 - j)) for j in range(3)]
    check(tag + "(T) p^(3-j) b_j regular at p=0 (regular singular point)", all(sp.denom(v).subs(p, 0) != 0 for v in Bc))
    B0 = [v.subs(p, 0) for v in Bc]
    ind = sp.expand(s*(s - 1)*(s - 2) + B0[2]*s*(s - 1) + B0[1]*s + B0[0])
    check(tag + "(T) indicial polynomial of the telescoper at p=0 is s^3", ind == s**3, ind)
    # L annihilates sqrt(A2)*H(u(p)) modulo the classical operator.  State sqrt(A2)*(g0 H0 + g1 H1 + g2 H2), H_i = (theta^i H)(u(p)).
    v = sp.Symbol('v'); Hs = sp.symbols('H0 H1 H2'); H3 = sp.Symbol('H3')
    h3 = sp.solve(ode(v, *Hs, H3), H3)[0].subs(v, u)
    assert sp.expand(h3 - sum(sp.diff(h3, Hs[i])*Hs[i] for i in range(3))) == 0
    h3c = [sp.diff(h3, Hs[i]) for i in range(3)]
    lam = sp.diff(u, p)/u; la = sp.diff(A2, p)/(2*A2)
    def dd(g):
        n = [sp.diff(g[i], p) + la*g[i] for i in range(3)]
        n[1] += lam*g[0]; n[2] += lam*g[1]
        for i in range(3): n[i] += lam*g[2]*h3c[i]
        return [sp.cancel(w) for w in n]
    g = [sp.Integer(1), sp.Integer(0), sp.Integer(0)]; tot = [b[0]*g[i] for i in range(3)]
    for j in range(1, 4):
        g = dd(g); tot = [tot[i] + b[j]*g[i] for i in range(3)]
    check(tag + "(T) telescoper annihilates sqrt(A2)*H(u(p)) modulo the classical operator (coefficients of H, theta H, theta^2 H vanish)", all(zero(w) for w in tot), el())
    check(tag + "(T) sqrt(A2)(0) = 1, u(0) = 0", A2.subs(p, 0) == 1 and u.subs(p, 0) == 0)

    # ------------------------------------------------------------------ (S): second-order telescoper
    b, c = load_cert(which + '_sat'); c = sp.Matrix([c])
    check(tag + "(S) certificate file: 3 telescoper coefficients, b_2 = 1", len(b) == 3 and b[2] == 1)
    # f = c0*F + c1*(u/u')*(F' - la*F) - den*F_1 = sum_k l0(k).e_k
    a1 = sp.cancel(c1*u/sp.diff(u, p)); a0 = sp.cancel(c0 - a1*la)
    l0 = (a0*r0 + a1*Dr(r0, M) - den*k*r0).applyfunc(sp.cancel)
    ls = [l0]
    for j in range(2): ls.append(Dr(ls[-1], M))
    lhs = sum((b[j]*ls[j] for j in range(3)), sp.zeros(1, 4))
    res = c.subs(k, k + 1)*S - c - lhs
    check(tag + "(S) certificate identity  sum_j b_j l_j = c(k+1) S(k) - c(k)  exactly in Q(k,p)", all(zero(v) for v in res), el())
    check(tag + "(S) c(k,p) is a polynomial in k of degree <= 3", all(kfree(v) for v in c) and all(sp.Poly(sp.numer(sp.together(v)), k).degree() <= 3 for v in c))
    check(tag + "(S) pole order of c at p=0 is <= 2", max(pole_order_at_0(v) for v in c) <= 2, "order %d" % max(pole_order_at_0(v) for v in c))
    check(tag + "(S) boundary term c(0).e_0 = 0", zero((c.subs(k, 0)*E0)[0]))
    check(tag + "(S) a0, a1, den regular at p=0", all(sp.denom(sp.together(w)).subs(p, 0) != 0 for w in (a0, a1, den)))
    vals = [sp.cancel(w) for w in b[:2]]
    check(tag + "(S) p=0 is an ordinary point of f'' + b1 f' + b0 f = 0", all(sp.denom(w).subs(p, 0) != 0 for w in vals), "b0(0)=%s, b1(0)=%s" % (vals[0].subs(p, 0), vals[1].subs(p, 0)))
    ok = True
    for kk in range(3):
        fk = (l0.subs(k, kk)*ebasis(kk, x, Y, z))[0]
        Lt = sum(b[j]*sp.diff(fk, p, j) for j in range(3))
        Rt = (c.subs(k, kk + 1)*ebasis(kk + 1, x, Y, z))[0] - (c.subs(k, kk)*ebasis(kk, x, Y, z))[0]
        ok &= zero(Lt - Rt)
    check(tag + "(S) direct check of the telescoping relation with explicit Legendre polynomials, k=0..2", ok, el())

    # ------------------------------------------------------------------ formal power series
    N = 60; PS.N = N
    P = PS([0, 1]); one = PS([1])
    def ev(expr):
        n, d = sp.fraction(sp.together(expr))
        f = lambda q: sum((P**i*int(cf) for (i,), cf in sp.Poly(q, p).terms()), PS([0]))
        return f(n)/f(d)
    xs, Ys, zs = ev(x), ev(Y), ev(z)
    U0 = one; U1 = xs; V = one; W = Ys; zk = one; F = PS([0]); F1 = PS([0])
    for kk in range(N):
        t = sp.binomial(2*kk, kk)
        tk = (U0*V*zk)*int(t); F = F + tk; F1 = F1 + tk*kk
        U0, U1 = U1, (U1*xs*(2*kk + 3) - U0*(kk + 1))/(kk + 2)
        Vn = (W*(4*kk + 3) - V*(2*kk + 1))/(2*kk + 2)
        W = (Ys*Vn*(4*kk + 5) - W*(2*kk + 2))/(2*kk + 3); V = Vn
        zk = zk*zs
    Hc = H_coeffs(which, N); H = PS(Hc); us = ev(u)
    Hu = H.comp(us); tHu = H.theta().comp(us); rt = ev(A2).sqrt()
    f = ev(c0)*F + ev(a1)*(PS([(i + 1)*cf for i, cf in enumerate(F.co()[1:])]) - ev(la)*F) - ev(den)*F1
    vf = f.val()   # the derivative loses one order of precision, so f is known mod p^(N-1)
    check(tag + "(S) f = c0 F + c1 (u/u')(F' - (A2'/2A2) F) - den F_1 is O(p^2)  [exact power series; in fact 0 mod p^%d]" % (N - 1), vf is None or vf >= N - 1, "valuation %s" % vf)
    check(tag + "(T) as formal power series:  F - sqrt(A2) H(u) = O(p^%d)" % N, (F - rt*Hu).val() is None)
    check(tag + "(S) as formal power series:  F_1 - sqrt(A2)(c0 H + c1 theta H)(u)/den = O(p^%d)" % N, (F1 - rt*(ev(c0)*Hu + ev(c1)*tHu)/ev(den)).val() is None)
    check(tag + "sanity: a deliberately perturbed identity is detected", (F1 - rt*(ev(c0)*Hu + (ev(c1) + P**7)*tHu)/ev(den)).val() == 8)
    # remark (not used in the proofs): H has the classical combinatorial coefficients
    from math import comb
    if which == 'A':
        seq = [sum(comb(n, j)**4 for j in range(n + 1)) for n in range(200)]; nm = "sum_j C(n,j)^4"
    else:
        seq = [sum(comb(n, j)**2*comb(2*j, j)*comb(2*n - 2*j, n - j) for j in range(n + 1)) for n in range(200)]; nm = "Domb numbers"
    check(tag + "remark (not used): Taylor coefficients of H agree with %s for n < 200" % nm, H_coeffs(which, 200) == seq)

if __name__ == "__main__":
    which = sys.argv[1:] or ['A', 'B']
    print("verify_certificates.py: symbolic verification of the telescoping certificates (curves %s)" % ", ".join(which))
    for w in which:
        run(w)
    finish("verify_certificates.py")
