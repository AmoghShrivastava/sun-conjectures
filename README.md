# Proofs of conjectures of Zhi-Wei Sun on series identities

Write-ups, certificates and verification scripts for proofs of conjectural series identities posed by Z.-W. Sun.

| Folder | Result | Source of the conjecture |
| --- | --- | --- |
| [`conjecture-4.23/`](conjecture-4.23/) | A series with `binom(4k,k)` and harmonic numbers equal to `-pi^2/4`, plus a one-parameter family `S(T) = 3 Li_2(1/T)` | Conjecture 4.23, eq. (4.25), of [arXiv:2307.03086v10](https://arxiv.org/abs/2307.03086) |

| [`conjectures-4.21-4.19-4.3/`](conjectures-4.21-4.19-4.3/) | Conjecture 4.21 (values `3 log^2 2`, `-pi^2/2`), Conjecture 4.19 (values in terms of `L(2, chi_{-3})`), Conjecture 4.3(i) eq. (4.8) (value `pi^2/6`); also a short second proof of the family `S(T) = 3 Li_2(1/T)` | [arXiv:2307.03086v10](https://arxiv.org/abs/2307.03086) |

| [`typeX-series/`](typeX-series/) | The three "type X" Ramanujan-type series for `1/pi` involving `binom(2k,k) T_k(b,c) T_{2k}(b*,c*)` (computer-assisted; reduction to level-10 and level-6 modular evaluations) | Conjecture 2.1 of [arXiv:2603.29973v3](https://arxiv.org/abs/2603.29973) |

## Papers

| Paper | aiXiv |
| --- | --- |
| Conjecture 4.23 and the family S(T) = 3 Li_2(1/T) | [aiXiv:2612.09708](https://aixiv.online/abs/2612.09708) |
| Conjectures 4.21, 4.19, 4.3(i) | [aiXiv:2612.09709](https://aixiv.online/abs/2612.09709) |
| Type X series for 1/pi (Conjecture 2.1) | [aiXiv:2612.10105](https://aixiv.online/abs/2612.10105) |

## Status and caveats (please read)

* The proofs were **found by AI** (Claude, Anthropic) agents directed by the author and **checked by separate AI agents** and computer algebra.
* **Lean 4:** Conjectures 4.23, 4.21, 4.19 and 4.3(i) are fully formalised in Lean 4 + Mathlib in [`lean/`](lean/) (no `sorry`, no hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound` only). See [`lean/Challenge.lean`](lean/Challenge.lean) for the exact formal statements and [`lean/STATUS.txt`](lean/STATUS.txt) for conventions; `lean/` is also packaged for the Palomar registry (see [`lean/README.md`](lean/README.md)). The three type X series are **not** formalised; their proofs are computer-assisted (certificates + ball arithmetic).
* None of this has yet been **reviewed by a human expert**. For the Lean results, what remains to check by eye is only that the formal statements match Sun's.
* Novelty: no prior proofs were found as of 8 December 2026 (papers citing Sun's articles on Google Scholar, arXiv searches, Sun's homepage). That search may have missed something.

Corrections are very welcome: please open an issue.

## License

Code: MIT ([`LICENSE`](LICENSE)), covering the Python scripts in `verify/`, `paper_check.py`, the Lean code in `lean/` and the other source files. Papers: CC BY 4.0; each `paper/` folder carries its own `paper/LICENSE`, which takes precedence for that folder.
