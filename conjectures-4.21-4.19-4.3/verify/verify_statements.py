#!/usr/bin/env python3
"""
verify_statements.py -- numerical confirmation of the five identities proved in the paper
(numbering of Z.-W. Sun, arXiv:2307.03086v10):

  (4.23), (4.24)  Conjecture 4.21   base (-2)^k      values 3 log^2 2,  -pi^2/2
  (4.21), (4.22)  Conjecture 4.19   base 9^(k-1)     values 27K/4,  4 pi log3/sqrt3 - 93K/4,  K = L(2,(./3))
  (4.8)           Conjecture 4.3(i) base 16^(-k)     value  pi^2/6
and of the two auxiliary identities  S_A = 3 Li_2(1/2)  (T = 2)  and  (4.25) = -pi^2/4  (T = -1).

This is a sanity check, not a proof.  Each series is summed directly up to N terms and an explicit
upper bound for the neglected tail is printed:
   |summand_k| <= 2000 k^2 (1 + log 4k) * w_k,     w_{k+1}/w_k <= rho     (k >= 1),
where w_k is the positive weight |base|^k/(k(3k-1)(3k-2)binom(4k,k))  [resp. binom(4k,k)/((3k+1)(3k+2)16^k)]
and rho = 27|base|/256 [resp. 16/27]; the two ratio inequalities are proved below as polynomial
inequalities.  Hence  |tail_N| <= w_N * sum_{j>=1} 2000 (N+j)^2 (1 + log 4(N+j)) rho^j.
NOTE: the base-9 series converge slowly (rho = 243/256 ~ 0.949): 2200 terms are used for ~30 digits.

Requires: sympy, mpmath.  Prints PASS/FAIL lines, exits nonzero on failure.
"""
import sys
import sympy as sp
import mpmath as mp

ok = True
def check(name, cond, info=""):
    global ok
    cond = bool(cond); ok &= cond
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + info + "]") if info else ""), flush=True)

# ---- ratio bounds (exact polynomial inequalities)
k = sp.Symbol('k')
# w_{k+1}/w_k = |x| k(3k-1)(3k-2)(3k+3) / ((4k+4)(4k+3)(4k+2)(4k+1))  <=  |x| 27/256
diff1 = sp.Poly(27*(4*k+4)*(4*k+3)*(4*k+2)*(4*k+1) - 256*k*(3*k-1)*(3*k-2)*(3*k+3), k)
# w_{k+1}/w_k = (4k+4)(4k+3)(4k+2)(4k+1) / (16 (k+1)(3k+3)(3k+4)(3k+5))  <=  16/27
diff2 = sp.Poly(16*16*(k+1)*(3*k+3)*(3*k+4)*(3*k+5) - 27*(4*k+4)*(4*k+3)*(4*k+2)*(4*k+1), k)
check("ratio bound for the weights 1/(k(3k-1)(3k-2)binom(4k,k)): difference polynomial has coefficients >= 0",
      all(c >= 0 for c in diff1.all_coeffs()), str(diff1.as_expr()))
check("ratio bound for the weights binom(4k,k)/((3k+1)(3k+2)16^k): difference polynomial has coefficients >= 0",
      all(c >= 0 for c in diff2.all_coeffs()), str(diff2.as_expr()))

def run(name, bracket, value, base, N, dps, k0=1, kind="inv", digits=None):
    """sum_{k=k0}^{N} bracket(k, H) * weight_k ;  kind 'inv': base^k/(k(3k-1)(3k-2)binom(4k,k)), 'dir': binom(4k,k)/((3k+1)(3k+2)16^k)."""
    mp.mp.dps = dps
    H = dict(H1=mp.mpf(0), H2=mp.mpf(0), H4=mp.mpf(0), Q1=mp.mpf(0), Q2=mp.mpf(0))   # H_{k-1}, H_{2k-1}, H_{4k-1}, H2_k, H2_{2k}
    tot = mp.mpf(0); maxratio = mp.mpf(0); bracket_ok = True
    if kind == "inv":
        wk = mp.mpf(base)/8          # k = 1: base/(k(3k-1)(3k-2)binom(4,1)) = base/8
        H['H2'] = mp.mpf(1); H['H4'] = mp.mpf(11)/6
    else:
        wk = mp.mpf(1)/2             # k = 0
    kk = k0
    while True:
        b = bracket(kk, H)
        if kk >= 1: bracket_ok &= abs(b) <= 2000*kk*kk*(1 + mp.log(4*kk))
        tot += b*wk
        if kk == N: break
        # advance k -> k+1
        if kind == "inv":
            r = mp.mpf(base)*kk*(3*kk-1)*(3*kk-2)*(3*kk+3)/((4*kk+4)*(4*kk+3)*(4*kk+2)*(4*kk+1))
            H['H1'] += mp.mpf(1)/kk; H['H2'] += mp.mpf(1)/(2*kk) + mp.mpf(1)/(2*kk+1)
            H['H4'] += sum(mp.mpf(1)/(4*kk+i) for i in range(4))
        else:
            r = mp.mpf((4*kk+4)*(4*kk+3)*(4*kk+2)*(4*kk+1))/(16*(kk+1)*(3*kk+3)*(3*kk+4)*(3*kk+5))
            H['Q1'] += mp.mpf(1)/(kk+1)**2; H['Q2'] += mp.mpf(1)/(2*kk+1)**2 + mp.mpf(1)/(2*kk+2)**2
        maxratio = max(maxratio, abs(r)); wk *= r; kk += 1
    rho = mp.mpf(27)*abs(base)/256 if kind == "inv" else mp.mpf(16)/27
    tail = abs(wk)*mp.nsum(lambda j: 2000*(N+j)**2*(1 + mp.log(4*(N+j)))*rho**j, [1, mp.inf])
    err = abs(tot - value)
    digits = digits or dps - 10
    check("%s" % name, err < mp.mpf(10)**(-digits) and tail < mp.mpf(10)**(-digits) and maxratio <= rho and bracket_ok,
          "N = %d, |sum - value| = %s, tail bound = %s, rho = %s, value = %s" % (N, mp.nstr(err, 3), mp.nstr(tail, 3), mp.nstr(rho, 6), mp.nstr(value, 25)))

P = lambda n: 77*n*n - 53*n + 10
PB = lambda n: 13*n*n - 15*n + 2
mp.mp.dps = 60
log2, log3, pi = mp.log(2), mp.log(3), +mp.pi
K = (mp.zeta(2, mp.mpf(1)/3) - mp.zeta(2, mp.mpf(2)/3))/9
Li2half = mp.polylog(2, mp.mpf(1)/2)
print("K = L(2,(./3)) =", mp.nstr(K, 30))

print("== Conjecture 4.21 (Theorem A), base (-2)^k")
run("(4.23): sum [(77k^2-53k+10)(H_{2k-1}-H_{k-1}) - (209k^2-113k+18)/(2k)] / (k(3k-1)(3k-2)(-2)^k C(4k,k)) = 3 log^2 2",
    lambda n, H: P(n)*(H['H2']-H['H1']) - mp.mpf(209*n*n-113*n+18)/(2*n), 3*log2**2, -mp.mpf(1)/2, 60, 50)
run("(4.24): sum [(77k^2-53k+10)(2H_{4k-1}-H_{2k-1}-H_{k-1}) + 11k - 27 + 6/k] / (k(3k-1)(3k-2)(-2)^k C(4k,k)) = -pi^2/2",
    lambda n, H: P(n)*(2*H['H4']-H['H2']-H['H1']) + 11*n - 27 + mp.mpf(6)/n, -pi**2/2, -mp.mpf(1)/2, 60, 50)
run("T = 2 of the family: sum [-(77k^2-53k+10)(H_{4k-1}-H_{k-1}) + (187k-59)/4 + 3/(2k)] / (k(3k-1)(3k-2)(-2)^k C(4k,k)) = 3 Li_2(1/2)",
    lambda n, H: -P(n)*(H['H4']-H['H1']) + mp.mpf(187*n-59)/4 + mp.mpf(3)/(2*n), 3*Li2half, -mp.mpf(1)/2, 60, 50)
print("== Conjecture 4.19 (Theorem B), base 9^(k-1)  [slow: ratio 243/256]")
run("(4.21): sum 9^(k-1) [(13k^2-15k+2)(3H_{2k-1}-4H_{k-1}) + 12(4k-1)] / (k(3k-1)(3k-2)C(4k,k)) = 27K/4",
    lambda n, H: (PB(n)*(3*H['H2']-4*H['H1']) + 12*(4*n-1))/9, 27*K/4, 9, 2200, 42, digits=30)
run("(4.22): sum 9^(k-1) [(13k^2-15k+2)(8H_{4k-1}-9H_{2k-1}) - 160k + 84] / (k(3k-1)(3k-2)C(4k,k)) = 4 pi log3/sqrt3 - 93K/4",
    lambda n, H: (PB(n)*(8*H['H4']-9*H['H2']) - 160*n + 84)/9, 4*pi*log3/mp.sqrt(3) - 93*K/4, 9, 2200, 42, digits=30)
print("== Conjecture 4.3(i) (Theorem C), base 16^(-k)")
run("(4.8): sum_{k>=0} C(4k,k)[(11k^2+8k+1)(H2_{2k} + (3/4)H2_k) + (4k+1)/(2k+1)] / ((3k+1)(3k+2)16^k) = pi^2/6",
    lambda n, H: (11*n*n+8*n+1)*(H['Q2'] + 0.75*H['Q1']) + mp.mpf(4*n+1)/(2*n+1), pi**2/6, None, 260, 50, k0=0, kind="dir")
print("== Conjecture 4.23 (T = -1 of the family; companion note), base (-8)^k")
run("(4.25): sum [(415k^2-343k+62)(H_{4k-1}-H_{k-1}) - (581k^2-229k-6)/(4k)] / (k(3k-1)(3k-2)(-8)^k C(4k,k)) = -pi^2/4",
    lambda n, H: (415*n*n-343*n+62)*(H['H4']-H['H1']) - mp.mpf(581*n*n-229*n-6)/(4*n), -pi**2/4, -mp.mpf(1)/8, 40, 50)

print("verify_statements.py:", "ALL PASS" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
