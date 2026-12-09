# A proof of Zhi-Wei Sun's Conjecture 4.23 (a series with binom(4k,k) and harmonic numbers)

This repository contains a write-up and machine-checkable certificates for a proof of the identity

```
 oo   (415k^2 - 343k + 62) (H_{4k-1} - H_{k-1})  -  (581k^2 - 229k - 6)/(4k)          pi^2
 SUM  ---------------------------------------------------------------------   =   -  ----
 k=1            k (3k-1) (3k-2) (-8)^k binom(4k,k)                                      4
```

where `H_n = 1 + 1/2 + ... + 1/n`. In LaTeX:

```latex
\sum_{k=1}^{\infty}\frac{(415k^2-343k+62)(H_{4k-1}-H_{k-1})-\frac{581k^2-229k-6}{4k}}
                        {k(3k-1)(3k-2)(-8)^k\binom{4k}{k}}=-\frac{\pi^2}{4}
```

This is Conjecture 4.23, eq. (4.25), of Z.-W. Sun, *New series involving binomial coefficients (II)*
([arXiv:2307.03086](https://arxiv.org/abs/2307.03086), version 10; the conjecture is dated 2025-02-17 there and
was Conjecture 4.12 in version 9). R. Le Lan, *Evaluations of series using the Beta function*
([arXiv:2609.22304](https://arxiv.org/abs/2609.22304)), lists it as a conjecture his method could not prove.

## What is proved

* **Theorem 1.** The identity above.
* **Theorem 2 (a one-parameter family).** For every complex `T` with `|T(1-T)^3| > 27/256`,

  ```
  SUM_{k>=1} [ P_T(k) (H_{4k-1} - H_{k-1}) + Q_T(k) ] / ( k(3k-1)(3k-2) binom(4k,k) (T(1-T)^3)^k )  =  3 Li_2(1/T),

  P_T(k) = -(4T-1)(16T^2-40T+27) k^2 + (48T^3-140T^2+128T-27) k - 2(4T^3-12T^2+12T-3),
  Q_T(k) = [ (8T+1)(16T^2-40T+27) k - (48T^3-128T^2+80T+27) ] / 4 + 3/(2k).
  ```

  `T = -1` is Theorem 1.
* **Specialisations, and what they do *not* give.**
  * `T = 2` gives the **sum** of the two identities of Sun's Conjecture 4.21 (eqs. (4.23), (4.24)); i.e. the two
    halves of that conjecture are equivalent. Neither half is proved in this note; both are proved in the
    companion note in [`../conjectures-4.21-4.19-4.3/`](../conjectures-4.21-4.19-4.3/).
  * `T = i/sqrt(3)` recovers Sun's (4.19), which was **already proved** by Le Lan; this is only another proof.

The proof: write the summand with the Beta function `B(k+a, 3k+1)`, remove the factor `(3k-1)(3k-2)` by a
telescoping (Gosper-type) step, sum under the integral sign, and evaluate the resulting integral of a rational
function times `log t` by an explicit Hermite reduction. Everything reduces to a handful of identities between
explicit rational functions ("certificates"), all printed in the paper.

* Paper: [`paper/sun423.pdf`](paper/sun423.pdf) (source: [`paper/sun423.tex`](paper/sun423.tex)).

## Status and caveats (please read)

* The proof was **found by AI** (Claude, Anthropic) agents directed by the author, and **checked by AI** agents:
  an exact and numerical audit of every step, an independent AI re-derivation with different certificates
  (Appendix A of the paper), and an audit of the general-`T` statement.
* All certificate identities are verified by computer algebra (the scripts below).
* It has **not yet been reviewed by a human expert**.
* The identity itself **has been formalised in Lean 4** (see "Lean" below); the general family (Theorem 2) has not.
* Novelty: we found no prior proof after checking the 27 Google Scholar citations of Sun's paper, arXiv searches
  and Sun's homepage, as of 8 December 2026. That search was also done by AI agents and may have missed something.

Treat the result accordingly until it has been independently refereed. Corrections are very welcome (open an issue).

## How to verify

Requirements: Python 3 with `sympy` and `mpmath` (nothing else).

```bash
pip install -r verify/requirements.txt
bash verify/run_all.sh          # runs everything (a few minutes), writes verify/output.txt
```

| script | what it checks |
| --- | --- |
| `verify/verify_conjecture.py` | numerical value of the series (exact rational partial sums + floating point) vs `-pi^2/4`, 50+ digits. A sanity check, not a proof. |
| `verify/verify_proof_T_minus1.py` | every exact identity in the proof of Theorem 1; the telescoped partial sums in exact rational arithmetic; each analytic step numerically (40 digits). |
| `verify/verify_family.py` | every exact identity of Theorem 2 with `T` symbolic; the specialisations `T = -1, 2, i/sqrt(3)`; numerics at 15 real and complex `T` (45 digits). |
| `verify/verify_independent.py` | the certificates of the independent second derivation (Appendix A); `verify/certificates_independent.txt` records its explicit intermediate functions. |
| `paper_check.py` | extracts every certificate formula from the LaTeX source (between `%%CHECK` markers) and re-verifies all identities from the formulas *exactly as typeset*. |

Each script prints `PASS`/`FAIL` lines and exits with a nonzero status on any failure. The output of a full run
is in [`verify/output.txt`](verify/output.txt).

To rebuild the PDF: `cd paper && pdflatex sun423.tex && pdflatex sun423.tex`.

## Lean

The conjectured identity is formally verified in Lean 4 + Mathlib: `Sun423.sun_conjecture_4_23` in [`../lean/`](../lean/) (no `sorry`, standard axioms only). See [`../lean/STATUS.txt`](../lean/STATUS.txt).

## How to cite

```bibtex
@misc{shrivastava2026sun423,
  author = {Amogh Shrivastava},
  title  = {A proof of a conjecture of {Z.-W.} {S}un on a series involving $\binom{4k}{k}$ and harmonic numbers},
  year   = {2026},
  note   = {Proof found and checked by Claude (Anthropic) AI agents directed by the author; not yet reviewed by a human expert}
}
```

## References

* Z.-W. Sun, *New series involving binomial coefficients (II)*, accepted by Acta Math. Sin. (Engl. Ser.);
  [arXiv:2307.03086](https://arxiv.org/abs/2307.03086).
* R. Le Lan, *Evaluations of series using the Beta function*, [arXiv:2609.22304](https://arxiv.org/abs/2609.22304).
* B. Jiang and Z.-W. Sun, *On series identities involving binom(4k,k) and harmonic numbers*,
  [arXiv:2601.18645](https://arxiv.org/abs/2601.18645).

## License

Code: MIT ([`LICENSE`](LICENSE)). Paper: CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)).
