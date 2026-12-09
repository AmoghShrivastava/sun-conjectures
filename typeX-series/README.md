# Proof of Z.-W. Sun's "type X" series for 1/π

This repository contains a write-up, machine-checkable certificates and verification scripts for a proof of the
three series of **Conjecture 2.1** of Z.-W. Sun, *Various conjectural series identities*
([arXiv:2603.29973](https://arxiv.org/abs/2603.29973), version 3). Sun found the first two on 18 March 2026 and
the third on 20 March 2026 and called them series of *type X*.

With `T_n(b,c)` = the coefficient of `x^n` in `(x^2 + b x + c)^n`:

```
(X1)  SUM_{k>=0} (24k+5)   / (76^2)^k   * C(2k,k) T_k(1,-12)  T_2k(8,-3)  =  sqrt(38(120+73 sqrt 3)) / (6 pi)
(X2)  SUM_{k>=0} (585k+136)/ (-85^2)^k  * C(2k,k) T_k(8,-9)   T_2k(7,-9)  =  85 sqrt(255) / (6 pi)
(X3)  SUM_{k>=0} (16k+3)   / (-202^2)^k * C(2k,k) T_k(19,-20) T_2k(9,-5)  =  43 sqrt(101) / (75 pi)
```

In LaTeX:

```latex
\sum_{k=0}^\infty \frac{24k+5}{(76^2)^k}\binom{2k}{k}T_k(1,-12)T_{2k}(8,-3)=\frac{\sqrt{38(120+73\sqrt3)}}{6\pi},\quad
\sum_{k=0}^\infty \frac{585k+136}{(-85^2)^k}\binom{2k}{k}T_k(8,-9)T_{2k}(7,-9)=\frac{85\sqrt{255}}{6\pi},\quad
\sum_{k=0}^\infty \frac{16k+3}{(-202^2)^k}\binom{2k}{k}T_k(19,-20)T_{2k}(9,-5)=\frac{43\sqrt{101}}{75\pi}.
```

* Paper: [`paper/sun_typeX.pdf`](paper/sun_typeX.pdf) (source: [`paper/sun_typeX.tex`](paper/sun_typeX.tex)).

## What is proved

* **Theorem 1.1.** The identities (X1), (X2), (X3).
* **Theorems 2.3 and 2.4 (reduction on two rational curves).** In Legendre form the summands are
  `C(2k,k) P_k(x) P_2k(y) z^k`. Let `F = SUM C(2k,k) P_k(x) P_2k(y) z^k` and `F_1 = SUM k C(2k,k) P_k(x) P_2k(y) z^k`.
  * *Curve A* (`0 <= e < 1/4`): `x = (1-e)/(1+e)`, `y^2 = (1-2e)^2/(1+4e^2)`, `z = -e(1+e)/(1+4e^2)`. Then
    `F = sqrt(1+4e^2) H_A(-e)` and
    `F_1 = sqrt(1+4e^2) [ -2e(6e+5) H_A(-e) + (5+4e-16e^2) (theta H_A)(-e) ] / (10(1+4e))`,
    where `H_A` is the holomorphic solution of the third-order differential equation of the numbers `SUM_j C(n,j)^4`
    (level 10). (X3) is `e = 1/20`, (X2) is `e = 1/9`. For integers `n >= 5` this says
    `SUM C(2k,k) T_k(n-1,-n) T_2k(n-2,-n) / (-(n^2+4)^2)^k = (sqrt(n^2+4)/n) H_A(-1/n)`.
  * *Curve B* (`0 <= X < 1/16`), with `Q = 64X^3+32X^2-12X+1`: `x = 4X(2X-1)/(8X^2-4X+1)`, `y^2 = (8X-1)^2/Q`,
    `z = -2X(8X^2-4X+1)/Q`. Then `F = sqrt(Q/(1-4X)) H_B(X)` and
    `F_1 = sqrt(Q/(1-4X)) [ 8X(24X^2-3X-1) H_B(X) + 2(4X-1)(6X-1) (theta H_B)(X) ] / (3(1-4X)(64X^2+1))`,
    where `H_B` is the generating function of the Domb numbers (level 6). (X1) is `X = (2-sqrt 3)/8`.
* **Theorem 5.1 (three CM evaluations).**
  * (a) `SUM_n (SUM_j C(n,j)^4) (3n+1) (-1/20)^n = 5/(2 pi)` — this is S. Cooper's level 10 series
    (J. Ramanujan Math. Soc. 27 (2012), Theorem 5.2); it is re-proved here, so the paper is self-contained.
  * (b) `SUM_n D_n (n + (3-sqrt 3)/6) ((2-sqrt 3)/8)^n = (3+sqrt 3)/(3 pi)` for the Domb numbers `D_n`
    (we found no reference for this particular evaluation).
  * (c) `(theta H_A)(-1/9) + (2/5) H_A(-1/9) = 3 sqrt(3)/(5 pi)` for the analytic continuation of `H_A`
    (the point `-1/9` is outside the disc of convergence `|u| < 1/16`).

  (X3), (X1), (X2) follow from (a), (b), (c) respectively by exact algebra.

How the proof works: (1) the four reduction identities are proved by creative telescoping in the curve
parameter, with explicit telescopers and rational certificates (the large certificates are in
[`certificates/`](certificates)); (2) `H_A`, `H_B` are parametrised by a Hauptmodul and a weight-2 Eisenstein
series on `Gamma_0(10)`, `Gamma_0(6)`, proved from q-expansions with explicit valence bounds; (3) the CM
evaluations at `tau = (1+i)/2` (both levels) and `tau = (5+i sqrt 15)/10` (level 10; degree-3 modular equation,
Atkin–Lehner involution `W_5`, and a continuation path certified by interval arithmetic).

## Status and caveats (please read)

* The proofs were **found by AI** (Claude, Anthropic) agents directed by the author, and then **independently
  refereed by a separate AI agent** that wrote its own code for every step. The referee found five gaps in the
  first write-up (formal-to-analytic convergence; valence bounds; proof of the `W_5` action; certified root
  selection; certified continuation path); all five are closed in the paper and in the scripts here.
* The proofs are **computer-assisted**: exact computer algebra (SymPy) and exact power series / rigorous ball
  arithmetic (python-flint, i.e. FLINT/Arb).
* They have **not yet been reviewed by a human expert**.
* They have **not been formalised** in a proof assistant.
* There is **no cross-check in a second computer algebra system**: the original computations and the audit both
  use SymPy and FLINT. The certificates are plain text and can be checked in any system.
* Novelty: we found no prior proof as of 8 December 2026; Sun's paper is at v3 and none of the papers citing it
  that we could locate addresses Conjecture 2.1. This search was done with AI assistance and may have missed
  something. Theorem 5.1(a) is Cooper's; the modular parametrisations are classical.

Treat the results accordingly until they have been independently refereed. Corrections are very welcome.

## How to verify

Requirements: Python 3 with `sympy`, `mpmath` and `python-flint`.

```bash
pip install -r verify/requirements.txt
bash verify/run_all.sh          # runs everything, writes verify/output.txt
```

Total runtime is about 10 minutes on one core, almost all of it in `verify_certificates.py`
(curve A: 1–2 minutes, curve B: 5–8 minutes). `python3 verify/verify_certificates.py A` (or `B`) runs one curve.

| script | what it checks |
| --- | --- |
| `verify/verify_statements.py` | Numerical value of (X1)–(X3): exact rational partial sums of 420 terms vs the closed forms, agreement to more than 60 digits; also Theorem 5.1(a),(b) numerically. A sanity check, not a proof. |
| `verify/verify_certificates.py` | Theorems 2.3/2.4. Rebuilds the shift and derivative matrices from the Legendre recurrences and tests them against explicit Legendre polynomials; verifies the four certificate identities **fully symbolically** (numerators expand to the zero polynomial in `Z[k,p]`; no sampling); checks all side conditions (degree in `k`, pole orders, boundary terms, local exponents `s^3`, the telescoper annihilates the closed form, ordinary point and initial terms for the companion identities); independently confirms the four identities as power series to `O(p^60)`. |
| `verify/verify_modular.py` | Section 4. Newman's conditions and Ligozat orders (Hauptmoduln); every modular identity with its valence bound and exact q-expansion to `O(q^150)`; the degree-3 modular equation on `X_0(30)`; the symbolic derivation that `Z` as a function of `X` satisfies the classical differential equation; the `W_5` action. |
| `verify/verify_cm.py` | Section 5. Exact matrix facts for the CM points; root selection certified with 400-bit ball arithmetic; every exact value (`t_0, X_0, W_0, R_0, kappa, lambda`); non-vanishing hypotheses; rigorous enclosures of the continuation paths for all `y >= Im(tau_0)`. |
| `verify/verify_assembly.py` | Section 6 and the elementary facts of Section 3.5: Sun's parameters are points of the curves; the exact assembly of the three right-hand sides; convergence and positivity on the parameter segments. |
| `paper_check.py` | Extracts the formulas of the paper from the LaTeX source (between `%%CHECK` markers, plus literal strings) and re-verifies them, exactly as typeset, against the certificate files and fresh exact computations. |

Each script prints `PASS`/`FAIL` lines and exits with a nonzero status on any failure. The output of a full run
is in [`verify/output.txt`](verify/output.txt).

To rebuild the PDF: `cd paper && pdflatex sun_typeX.tex && pdflatex sun_typeX.tex`.

## Repository layout

```
paper/sun_typeX.tex, sun_typeX.pdf   the paper (CC BY 4.0, see paper/LICENSE)
certificates/cert_{A,B}_{G,sat}.txt  the four telescoping certificates; certificates/README.txt explains the format
verify/                              verification scripts, run_all.sh, requirements.txt, output.txt
paper_check.py                       consistency check of the LaTeX source against the data
LICENSE                              MIT (code and certificates)
```

## Citations

* Z.-W. Sun, *Various conjectural series identities*, arXiv:2603.29973v3 (2026) — source of the conjecture.
* S. Cooper, *Level 10 analogues of Ramanujan's series for 1/π*, J. Ramanujan Math. Soc. 27 (2012), 59–76.
* H. H. Chan, S. H. Chan, Z. Liu, *Domb's numbers and Ramanujan–Sato type series for 1/π*, Adv. Math. 186 (2004), 396–410.
* Earlier types of Sun's series: H. H. Chan, J. Wan, W. Zudilin, *Legendre polynomials and Ramanujan-type series
  for 1/π*, Israel J. Math. 194 (2013), 183–207; J. Wan, W. Zudilin, *Generating functions of Legendre
  polynomials: a tribute to Fred Brafman*, J. Approx. Theory 164 (2012), 488–503; W. Zudilin, *A generating
  function of the squares of Legendre polynomials*, arXiv:1210.2493; L. Wang, Y. Yang, *Ramanujan-type
  1/π-series from bimodular forms*, arXiv:2003.02572.

To cite this work:

```
A. Shrivastava, Proof of Z.-W. Sun's type X series for 1/pi, 2026 (this repository).
```

## License

Code and certificates: MIT ([`LICENSE`](LICENSE)). Paper: CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)).
