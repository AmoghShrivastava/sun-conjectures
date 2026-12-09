# Proofs of three conjectures of Zhi-Wei Sun on series with binom(4k,k) and harmonic numbers

This repository contains a write-up, with verification scripts, of proofs of five series identities
conjectured by Z.-W. Sun in *New series involving binomial coefficients (II)*.

**Numbering.** All conjecture and equation numbers refer to **version 10** of the arXiv preprint,
[arXiv:2307.03086v10](https://arxiv.org/abs/2307.03086v10) (accepted by Acta Math. Sin. (Engl. Ser.) 42 (2026)).
The numbering changed between versions, so always check the version.

Notation: `H_n = 1 + 1/2 + ... + 1/n`, `H2_n = 1 + 1/2^2 + ... + 1/n^2`, `C(4k,k)` = binomial coefficient,
`K = L(2,(./3)) = 1 - 1/2^2 + 1/4^2 - 1/5^2 + ... = 0.7813024128...`.

## What is proved

**Theorem A (Conjecture 4.21, eqs. (4.23), (4.24)).**

```
SUM_{k>=1} [ (77k^2-53k+10)(H_{2k-1} - H_{k-1}) - (209k^2-113k+18)/(2k) ] / ( k(3k-1)(3k-2) (-2)^k C(4k,k) )  =  3 log^2 2

SUM_{k>=1} [ (77k^2-53k+10)(2H_{4k-1} - H_{2k-1} - H_{k-1}) + 11k - 27 + 6/k ] / ( k(3k-1)(3k-2) (-2)^k C(4k,k) )  =  -pi^2/2
```

**Theorem B (Conjecture 4.19, eqs. (4.21), (4.22)).**

```
SUM_{k>=1} 9^(k-1) [ (13k^2-15k+2)(3H_{2k-1} - 4H_{k-1}) + 12(4k-1) ] / ( k(3k-1)(3k-2) C(4k,k) )  =  27K/4

SUM_{k>=1} 9^(k-1) [ (13k^2-15k+2)(8H_{4k-1} - 9H_{2k-1}) - 160k + 84 ] / ( k(3k-1)(3k-2) C(4k,k) )  =  4 pi log(3)/sqrt(3) - 93K/4
```

**Theorem C (Conjecture 4.3(i), eq. (4.8)).**

```
SUM_{k>=0} C(4k,k) [ (11k^2+8k+1)(H2_{2k} + (3/4) H2_k) + (4k+1)/(2k+1) ] / ( (3k+1)(3k+2) 16^k )  =  pi^2/6
```

**Also included: a short proof of a one-parameter family.** For every complex `T` with `|T(1-T)^3| > 27/256`,

```
SUM_{k>=1} [ P_T(k)(H_{4k-1} - H_{k-1}) + Q_T(k) ] / ( k(3k-1)(3k-2) C(4k,k) (T(1-T)^3)^k )  =  3 Li_2(1/T),

P_T(k) = -(4T-1)(16T^2-40T+27) k^2 + (48T^3-140T^2+128T-27) k - 2(4T^3-12T^2+12T-3),
Q_T(k) = [ (8T+1)(16T^2-40T+27) k - (48T^3-128T^2+80T+27) ] / 4 + 3/(2k).
```

`T = -1` is Sun's Conjecture 4.23 (eq. (4.25), value `-pi^2/4`), which is the subject of a companion note
(*A proof of a conjecture of Z.-W. Sun on a series involving binom(4k,k) and harmonic numbers*), where the
family is proved by a different, longer method. `T = 2` is used here in the proof of (4.24).

* Paper: [`paper/sun_harmonic.pdf`](paper/sun_harmonic.pdf) (source: [`paper/sun_harmonic.tex`](paper/sun_harmonic.tex)).

### Method in one paragraph

The numbers `H_{4k-1} - H_{k-1}` come from differentiating a Beta integral, but `H_{2k-1}` and `H2_{2k}` do
not. The proofs use a telescoping identity `a_k = 3(b_{k-1} - b_k)` with `b_n` an integral of `z^n`,
`z ~ m^3(1-m)`, Abel summation, a rational parametrisation of the curve `w^2 = const * m^3(1-m)`, and then
a specific factorisation in each case that reduces everything to dilogarithm values. These are evaluated
by elementary means (A), by the five-term relation of the Bloch-Wigner dilogarithm (B), and by a known
dilogarithm identity for the tribonacci constant (C).

## Prior work and attribution

* **Jiang-Sun** ([arXiv:2601.18645](https://arxiv.org/abs/2601.18645)) proved the first three identities of what
  is Conjecture 4.3(i) in v10 (eqs. (4.5)-(4.7)), but not (4.8). Their paper uses an older numbering of
  Sun's conjectures, shifted by one relative to v10.
* **R. Le Lan** ([arXiv:2609.22304](https://arxiv.org/abs/2609.22304), and his note *On series involving
  binom(4k,k)^{-1}*) proved (4.19) and (4.20), and states that he was not able to prove the `H_{2k-1}`
  formulas (4.21)-(4.24) nor (4.25).
* **The dilogarithm identity used for Theorem C is NOT new.** We show that (4.8) is equivalent to

  ```
  10 Li_2(v) + 14 Li_2(-v) + 6 Li_2(-v^2) - 4 Li_2(-v^4) = -pi^2/6,      v^3 + v^2 + v = 1,  v = 0.5436890126...
  ```

  This follows from L. Lewin, *The dilogarithm in algebraic fields*, J. Austral. Math. Soc. (A) 33 (1982)
  302-330, Section 5.9.1, eqs. (100b), (100c),

  ```
  Li_2(v^4) = 3 Li_2(v^2) + 4 Li_2(v) - pi^2/2 + 4 log^2 v,
  Li_2(v^8) = 4 Li_2(v^4) - Li_2(v^2) - 4 Li_2(v) + pi^2/3 - 2 log^2 v,
  ```

  together with the duplication formula. The paper credits Lewin and additionally gives a self-contained
  re-proof from the five-term relation.

## Status and caveats (please read)

* The proofs were **found by AI** (Claude, Anthropic) agents directed by the author, and **checked by AI**:
  each proof was independently refereed by a separate AI agent with its own code, written from scratch.
  The gap-closures requested by those referees (dominating functions, branch arguments, the certification of
  `arg(eta_1) + arg(eta_2) = 2 pi/3`, the branch of `G = 1 + xG^4`, the symbolic general-`T` check of
  `P_T`, `Q_T`) are incorporated in the paper.
* They have **not yet been reviewed by a human expert**.
* The five conjectured identities **have been formalised in Lean 4** + Mathlib (no `sorry`, standard axioms only): see [`../lean/`](../lean/) and [`../lean/STATUS.txt`](../lean/STATUS.txt).
* The exact identities are verified with `sympy`; the numerical checks are confirmations, not proofs.
* Novelty: we found no prior proof of (4.21)-(4.24) or (4.8) as of 8 December 2026, after checking the papers
  citing Sun's article, arXiv and Sun's homepage. That search was also carried out by AI agents and may have
  missed something.
* The statements of Sun's conjectures and the equation numbers quoted from Lewin's paper were transcribed by
  AI agents; please compare with the original sources.
* Remark 4.1 of the paper records a *numerical observation* for `T = 3/2` that is **not proved**.

Treat the results accordingly until they have been independently refereed. Corrections are very welcome
(open an issue).

## How to verify

Requirements: Python 3 with `sympy` and `mpmath` (nothing else).

```bash
pip install -r verify/requirements.txt
bash verify/run_all.sh          # runs everything (about half a minute), writes verify/output.txt
```

| script | what it checks |
| --- | --- |
| `verify/verify_statements.py` | numerical values of the five series (and of the `T = 2`, `T = -1` family members) with explicit tail bounds. The base-9 series of Theorem B converge slowly (ratio 243/256 ~ 0.949): 2200 terms are summed, tail bound < 1e-46, agreement to 30+ digits. A sanity check, not a proof. |
| `verify/verify_A.py` | Lemma 2.1; the family certificates with `T`, `k` symbolic and numerics at 9 real/complex `T`; every exact identity and every intermediate equality of the proof of Theorem A (40 digits). |
| `verify/verify_B.py` | every exact identity of the proof of Theorem B (arithmetic in Q(sqrt(-3)), the five-term orbit, the final linear algebra); interval-arithmetic certificate for the argument sum; every intermediate equality numerically (30 digits; `DPS=42 python3 verify/verify_B.py` for more). |
| `verify/verify_C.py` | every exact identity of the proof of Theorem C (Fuss-Catalan series, rational identities, exact arithmetic in Q(v) for the five-term instances, symbolic proof of Rogers' five-term relation); numerics at 45 digits, including Lewin's two identities. |
| `paper_check.py` | extracts the formulas between `%%CHECK` markers from the LaTeX source and re-verifies the identities of the paper from the formulas *exactly as typeset*; further displayed equalities are re-checked numerically. |

Each script prints `PASS`/`FAIL` lines and exits with a nonzero status on any failure. The output of a full
run is in [`verify/output.txt`](verify/output.txt).

To rebuild the PDF: `cd paper && pdflatex sun_harmonic.tex && pdflatex sun_harmonic.tex`.

## How to cite

```bibtex
@misc{shrivastava2026sunharmonic,
  author = {Amogh Shrivastava},
  title  = {Proofs of three conjectures of {Z.-W.} {S}un on series involving $\binom{4k}{k}$ and harmonic numbers},
  year   = {2026},
  note   = {Proofs found and checked by Claude (Anthropic) AI agents directed by the author; not yet reviewed by a human expert}
}
```

## References

* Z.-W. Sun, *New series involving binomial coefficients (II)*, Acta Math. Sin. (Engl. Ser.) 42 (2026), accepted;
  [arXiv:2307.03086v10](https://arxiv.org/abs/2307.03086v10).
* B. Jiang and Z.-W. Sun, *On series identities involving binom(4k,k) and harmonic numbers*,
  [arXiv:2601.18645](https://arxiv.org/abs/2601.18645).
* R. Le Lan, *Evaluations of series using the Beta function*, [arXiv:2609.22304](https://arxiv.org/abs/2609.22304);
  and the note *On series involving binom(4k,k)^{-1}*.
* L. Lewin, *The dilogarithm in algebraic fields*, J. Austral. Math. Soc. Ser. A 33 (1982), 302-330.
* L. Lewin, *Polylogarithms and Associated Functions*, North-Holland, 1981.
* D. Zagier, *The dilogarithm function*, in: Frontiers in Number Theory, Physics, and Geometry II, Springer, 2007, 3-65.

## License

Code: MIT ([`LICENSE`](LICENSE)). Paper: CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)).
