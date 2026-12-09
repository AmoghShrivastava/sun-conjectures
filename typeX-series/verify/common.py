"""
Shared data and helpers for the verification scripts of
"Proof of Z.-W. Sun's type X series for 1/pi".

Contents
  * PASS/FAIL bookkeeping (check, finish)
  * the two rational curves A, B and the closed forms of Theorems 2.3 / 2.4 (curve)
  * loader for the telescoping certificates in ../certificates
  * PS: exact truncated power series over Q (python-flint)
  * the modular data of Section 4 of the paper (levels 10 and 6)
Requires: sympy, python-flint.
"""
import os
import sys
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, "..", "certificates")

# ----------------------------------------------------------------------------- bookkeeping
_fail = 0
def check(name, cond, info=""):
    """Print a PASS/FAIL line and remember failures."""
    global _fail
    cond = bool(cond)
    if not cond:
        _fail += 1
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + str(info) + "]") if info != "" else ""), flush=True)
    return cond
def finish(script):
    if _fail:
        print("RESULT %s: %d check(s) FAILED" % (script, _fail))
        sys.exit(1)
    print("RESULT %s: all checks passed" % script)
    sys.exit(0)

# ----------------------------------------------------------------------------- curves
k, p = sp.symbols('k p')

def curve(which):
    """Data of curve A (parameter p = epsilon) or curve B (parameter p = X).
    Returns a dict with
      x, Y, z   : the rational parametrisation (Y = y^2)
      A2        : the radicand, F = sqrt(A2) * H(u)
      u         : argument of H
      c0, c1, den : F_1 = sqrt(A2) * (c0*H(u) + c1*(theta H)(u)) / den
      ode       : the classical operator, as a function of (v, h0, h1, h2, h3) with h_i = theta^i h
      sing      : finite singular points of the operator
    """
    if which == 'A':
        x = (1 - p)/(1 + p); Y = (1 - 2*p)**2/(1 + 4*p**2); z = -p*(1 + p)/(1 + 4*p**2)
        A2 = 1 + 4*p**2; u = -p
        c0 = -2*p*(6*p + 5); c1 = 5 + 4*p - 16*p**2; den = 10*(1 + 4*p)
        # theta^3 - 2v(2 theta+1)(3 theta^2+3 theta+1) - 4 v^2 (theta+1)(4 theta+3)(4 theta+5)
        ode = lambda v, h0, h1, h2, h3: h3 - 2*v*(6*h3 + 9*h2 + 5*h1 + h0) - 4*v**2*(16*h3 + 48*h2 + 47*h1 + 15*h0)
    elif which == 'B':
        Q = 64*p**3 + 32*p**2 - 12*p + 1
        x = 4*p*(2*p - 1)/(8*p**2 - 4*p + 1); Y = (8*p - 1)**2/Q; z = -2*p*(8*p**2 - 4*p + 1)/Q
        A2 = Q/(1 - 4*p); u = p
        c0 = 8*p*(24*p**2 - 3*p - 1); c1 = 2*(4*p - 1)*(6*p - 1); den = 3*(1 - 4*p)*(64*p**2 + 1)
        # theta^3 - 2v(2 theta+1)(5 theta^2+5 theta+2) + 64 v^2 (theta+1)^3
        ode = lambda v, h0, h1, h2, h3: h3 - 2*v*(10*h3 + 15*h2 + 9*h1 + 2*h0) + 64*v**2*(h3 + 3*h2 + 3*h1 + h0)
    else:
        raise ValueError(which)
    return dict(x=x, Y=Y, z=z, A2=A2, u=u, c0=c0, c1=c1, den=den, ode=ode)

def rec_A(n, a1, a2):
    """a_n from a_{n-1}=a1, a_{n-2}=a2 for the operator of curve A:  n^3 a_n = 2(2n-1)(3n^2-3n+1) a_{n-1} + 4(n-1)(4n-5)(4n-3) a_{n-2}."""
    return (2*(2*n - 1)*(3*n*n - 3*n + 1)*a1 + 4*(n - 1)*(4*n - 5)*(4*n - 3)*a2)
def rec_B(n, a1, a2):
    """operator of curve B:  n^3 a_n = 2(2n-1)(5n^2-5n+2) a_{n-1} - 64 (n-1)^3 a_{n-2}."""
    return (2*(2*n - 1)*(5*n*n - 5*n + 2)*a1 - 64*(n - 1)**3*a2)
def H_coeffs(which, N):
    """First N Taylor coefficients (exact integers) of the unique power-series solution H = 1 + ... of the operator."""
    rec = rec_A if which == 'A' else rec_B
    a = [1]
    for n in range(1, N):
        v = rec(n, a[n-1], a[n-2] if n >= 2 else 0)
        assert v % n**3 == 0
        a.append(v // n**3)
    return a

def load_cert(tag):
    """Read ../certificates/cert_<tag>.txt.  Returns (b, c): telescoper coefficients b_0..b_r (b_r = 1) and the 4 entries of c(k,p)."""
    lines = [l.strip() for l in open(os.path.join(CERT_DIR, "cert_%s.txt" % tag))]
    i = lines.index('')
    loc = {'k': k, 'p': p}
    b = [sp.sympify(s, locals=loc) for s in lines[1:i]]
    c = [sp.sympify(s, locals=loc) for s in lines[i+2:i+6]]
    assert len(c) == 4 and b[-1] == 1
    return b, c

# ----------------------------------------------------------------------------- exact power series
try:
    from flint import fmpq_poly, fmpq
    class PS:
        """Truncated power series over Q modulo q^N (N is a class attribute; set it before use)."""
        N = 80
        def __init__(s, c):
            s.p = c if isinstance(c, fmpq_poly) else fmpq_poly(list(c))
            if s.p.length() > PS.N:
                s.p = fmpq_poly(s.p.coeffs()[:PS.N])
        def co(s):
            c = s.p.coeffs(); return c + [fmpq(0)]*(PS.N - len(c))
        def __add__(s, o): return PS(s.p + (o.p if isinstance(o, PS) else o))
        __radd__ = __add__
        def __sub__(s, o): return PS(s.p - (o.p if isinstance(o, PS) else o))
        def __rsub__(s, o): return PS(o - s.p)
        def __neg__(s): return PS(-s.p)
        def __mul__(s, o): return PS(s.p*(o.p if isinstance(o, PS) else o))
        __rmul__ = __mul__
        def inv(s):
            c = s.co(); assert c[0] != 0
            r = [1/c[0]]
            for n in range(1, PS.N):
                r.append(-sum(c[j]*r[n-j] for j in range(1, n+1))/c[0])
            return PS(r)
        def __truediv__(s, o):
            return s*o.inv() if isinstance(o, PS) else PS(s.p/o)
        def __pow__(s, e):
            if e < 0: return s.inv()**(-e)
            r = PS([1]); b = s
            while e:
                if e & 1: r = r*b
                b = b*b; e >>= 1
            return r
        def sqrt(s):
            c = s.co(); assert c[0] == 1
            r = [fmpq(1)]
            for n in range(1, PS.N):
                r.append((c[n] - sum(r[j]*r[n-j] for j in range(1, n)))/2)
            return PS(r)
        def theta(s): return PS([i*c for i, c in enumerate(s.co())])
        def dil(s, d):
            out = [fmpq(0)]*PS.N
            for i, c in enumerate(s.co()):
                if i*d < PS.N: out[i*d] = c
            return PS(out)
        def shift(s, m): return PS([0]*m + s.co())
        def comp(s, b):
            """s(b) for a series b with b(0) = 0."""
            res = PS([0]); bp = PS([1])
            for c in s.co():
                res = res + bp*c; bp = bp*b
            return res
        def val(s):
            """index of the first nonzero coefficient, or None if the truncated series is 0."""
            for i, c in enumerate(s.co()):
                if c != 0: return i
            return None
    def ps_eval(expr, var, ser):
        """Evaluate a rational function expr(var) (sympy, rational coefficients) at the power series ser."""
        n, d = sp.fraction(sp.together(expr))
        def pe(P):
            res = PS([0])
            for (i,), c in sp.Poly(P, var).terms():
                res = res + ser**i*fmpq(int(c.p), int(c.q))
            return res
        dd = pe(d)
        return pe(n)/dd
except ImportError:      # scripts that need PS will fail loudly
    PS = None

# ----------------------------------------------------------------------------- modular data (Section 4)
T, T1 = sp.symbols('t t1')
F_ = sp.Rational
LEVEL = {
  10: dict(
    index=18,
    eta={2: 1, 10: 3, 1: -3, 5: -1},                                   # t = eta(2tau) eta(10tau)^3 / (eta(tau)^3 eta(5tau))
    Zc={1: F_(-1, 12), 2: F_(-2, 12), 5: F_(5, 12), 10: F_(10, 12)},   # Z = sum c_d E2(d tau)
    X=T*(1 + 4*T)*(1 + 5*T)/(1 + 8*T + 20*T**2)**2,
    G=T*(4*T + 1)*(5*T + 1)/(20*T**2 + 8*T + 1),
    R=(4000*T**4 + 2560*T**3 + 492*T**2 + 22*T - 1)/(6*(20*T**2 + 8*T + 1)**2),
    e4=(800000*T**6 + 800000*T**5 + 320000*T**4 + 64000*T**3 + 6400*T**2 + 260*T + 1)/(20*T**2 + 8*T + 1)**3,
    Nj=(800000*T**6 + 800000*T**5 + 320000*T**4 + 64000*T**3 + 6400*T**2 + 260*T + 1)**3,
    Dj=(4*T + 1)**2*(5*T + 1)**5,
    W=-(20*T**2 - 1)*(20*T**2 + 10*T + 1)/(20*T**2 + 8*T + 1)**2,
    curve='A'),
  6: dict(
    index=12,
    eta={2: 1, 6: 5, 1: -5, 3: -1},                                    # t = eta(2tau) eta(6tau)^5 / (eta(tau)^5 eta(3tau))
    Zc={1: F_(1, 6), 2: F_(-4, 6), 3: F_(-3, 6), 6: F_(12, 6)},
    X=-T*(1 + 9*T)/(1 + 8*T),
    G=T*(9*T + 1),
    R=-(12*T + 1)/(6*(8*T + 1)),
    e4=(12*T + 1)*(15552*T**3 + 3888*T**2 + 252*T + 1)/(8*T + 1)**2,
    Nj=(12*T + 1)**3*(15552*T**3 + 3888*T**2 + 252*T + 1)**3,
    Dj=(8*T + 1)**2*(9*T + 1)**3,
    W=(6*T + 1)*(12*T + 1)/(8*T + 1),
    curve='B'),
}
R5 = 4*(40*T**2 + 12*T + 1)/(20*T**2 + 8*T + 1)        # (5 E2(5tau) - E2(tau)) / Z   at level 10
PSI = (-T**4 + 400*T**3*T1**3 + 180*T**3*T1**2 + 24*T**3*T1 + 180*T**2*T1**3 + 75*T**2*T1**2 + 9*T**2*T1
       + 24*T*T1**3 + 9*T*T1**2 + T*T1 - T1**4)         # Psi(t(tau), t(3 tau)) = 0 at level 10
MU5 = -(5*T + 1)/(5*(4*T + 1))                         # t o W_5 at level 10
