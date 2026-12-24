# Lean 4 formalisation

Lean 4 + Mathlib proofs of six series identities conjectured by Zhi-Wei Sun in
*New series involving binomial coefficients (II)*, [arXiv:2307.03086v10](https://arxiv.org/abs/2307.03086v10).
This directory is also packaged for the [Palomar registry](https://palomar-registry.org/)
(selected project `lean`, see [Palomar packaging](#palomar-packaging) below).

| Result | Status |
|---|---|
| Conjecture 4.23, eq. (4.25) (`= -pi^2/4`) | **Formally verified** (`SunConjectures.conjecture_4_23`; development: `Sun423.sun_conjecture_4_23`) |
| Conjecture 4.21, eqs. (4.23), (4.24) (`= 3 log^2 2`, `= -pi^2/2`) | **Formally verified** (`SunConjectures.conjecture_4_21_eq_4_23`, `..._eq_4_24`; development: `Sun423.sun_conjecture_4_21_full`) |
| Conjecture 4.19, eqs. (4.21), (4.22) (`= 27K/4`, `= 4 pi log 3/sqrt 3 - 93K/4`, `K = L(2,(./3))`) | **Formally verified** (`SunConjectures.conjecture_4_19_eq_4_21`, `..._eq_4_22`; development: `Sun423.sun_conjecture_4_19`) |
| Conjecture 4.3(i), eq. (4.8) (`= pi^2/6`) | **Formally verified** (`SunConjectures.conjecture_4_3_i_eq_4_8`; development: `Sun423.sun_conjecture_4_3_i`) |

"Formally verified" means: the theorem is stated with Mathlib's `HasSum`, `harmonic`, `Nat.choose`,
`Real.pi`, `Real.log` and `Real.sqrt`, the project compiles with no `sorry` outside `Challenge.lean`,
and `#print axioms` lists only the standard axioms `propext`, `Classical.choice`, `Quot.sound`
(no extra axioms, no `native_decide`, no hypotheses). See `STATUS.txt` for the index conventions and
proof routes.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`. All files use the Lean module system.

    lake exe cache get
    lake build                 # builds Sun423, Challenge and Solution
    lake env lean Axioms.lean  # prints the axioms used by each main theorem

## Files

- `Challenge.lean` — the statement surface (134 lines): the six theorems, each with `sorry`, plus
  the two definitions they need (`SunConjectures.chi3`, `SunConjectures.K`). Imports Mathlib only.
- `Solution.lean` — the same declarations, proved from the development; two bridging lemmas
  (`Bridge.K_eq_Kc`, `Bridge.H2_eq`) translate between the Challenge's definitions and the
  development's.
- `Sun423/` — the proof development (about 7,000 lines in 26 files). `Sun423/Certificates.lean`
  (an older route to (4.25)) compiles but is not imported.
- `comparator.json`, `formalization.yaml` — Palomar configuration and metadata.
- `scripts/` — local checks copied from the PalomarTemplate (`verify-comparator.sh`;
  `validate-formalization.rb` adapted to this repository's MIT licence). The source-file check
  is at the repository root: `python3 scripts/check-lean-sources.py`.

## Palomar packaging

Form values: repository `AmoghShrivastava/sun-conjectures`, project path `lean`,
Comparator path `lean/comparator.json`, metadata path `lean/formalization.yaml`.
The licence is the repository-root `LICENSE` (MIT).

### The compared theorems, in plain language

Notation: `H_n = 1 + 1/2 + ... + 1/n` is the n-th harmonic number, `C(4k,k)` a binomial
coefficient. In Lean, each of Sun's sums over `k = 1, 2, 3, ...` is written over
`k = 0, 1, 2, ...` with Sun's `k` replaced by `k + 1`; this is only a renaming of the summation
index. Each theorem says that the series converges (absolutely) and has the stated sum.

1. `conjecture_4_23` (Sun's Conjecture 4.23, eq. (4.25)):
   `sum_{k>=1} [(415k^2-343k+62)(H_{4k-1}-H_{k-1}) - (581k^2-229k-6)/(4k)] / (k(3k-1)(3k-2)(-8)^k C(4k,k)) = -pi^2/4`.
2. `conjecture_4_21_eq_4_23` (Conjecture 4.21, eq. (4.23)):
   `sum_{k>=1} [(77k^2-53k+10)(H_{2k-1}-H_{k-1}) - (209k^2-113k+18)/(2k)] / (k(3k-1)(3k-2)(-2)^k C(4k,k)) = 3 log^2 2`.
3. `conjecture_4_21_eq_4_24` (Conjecture 4.21, eq. (4.24)):
   `sum_{k>=1} [(77k^2-53k+10)(2H_{4k-1}-H_{2k-1}-H_{k-1}) + 11k - 27 + 6/k] / (k(3k-1)(3k-2)(-2)^k C(4k,k)) = -pi^2/2`.
4. `conjecture_4_19_eq_4_21` (Conjecture 4.19, eq. (4.21)):
   `sum_{k>=1} 9^{k-1} [(13k^2-15k+2)(3H_{2k-1}-4H_{k-1}) + 12(4k-1)] / (k(3k-1)(3k-2) C(4k,k)) = 27K/4`.
5. `conjecture_4_19_eq_4_22` (Conjecture 4.19, eq. (4.22)):
   `sum_{k>=1} 9^{k-1} [(13k^2-15k+2)(8H_{4k-1}-9H_{2k-1}) - 160k + 84] / (k(3k-1)(3k-2) C(4k,k)) = 4 pi log 3/sqrt 3 - 93K/4`.
6. `conjecture_4_3_i_eq_4_8` (Conjecture 4.3(i), eq. (4.8)):
   `sum_{k>=0} C(4k,k)/((3k+1)(3k+2)16^k) [(11k^2+8k+1)(H^(2)_{2k} + (3/4)H^(2)_k) + (4k+1)/(2k+1)] = pi^2/6`,
   with `H^(2)_n = sum_{j=1}^n 1/j^2` written out as a finite sum.

The two compared definitions are `chi3`, the character `n -> (n/3)` (`1`, `-1`, `0` for
`n = 1, 2, 0 mod 3`), and `K = sum_{n>=1} chi3(n)/n^2 = 1 - 1/2^2 + 1/4^2 - 1/5^2 + ... = L(2,(./3))`.

### What is original and what is adapted

- The six statements are Sun's (arXiv:2307.03086v10), where they are conjectures with no proofs.
- The proofs are those of two preprints in this repository, also on aiXiv:
  [aiXiv:2612.09708](https://aixiv.online/abs/2612.09708) (Conjecture 4.23; folder `conjecture-4.23/`)
  and [aiXiv:2612.09709](https://aixiv.online/abs/2612.09709) (Conjectures 4.21, 4.19, 4.3(i);
  folder `conjectures-4.21-4.19-4.3/`). No earlier proofs were found in a literature search
  (as of 8 December 2026), which may have missed something.
- Standard facts used inside the Lean proof (log-Beta integrals, `zeta(2) = pi^2/6`, dilogarithm
  functional equations, Rogers' five-term relation, Landen's formula) are proved from Mathlib in
  `Sun423/`, not assumed. L. Lewin's 1982 dilogarithm relations give an alternative derivation of
  the identity used for (4.8) in the paper, but are not used in the Lean proof.
- Not formalised: the general family `S(T) = 3 Li_2(1/T)` for arbitrary `T` (only `T = -1` and
  `T = 2` are proved, as steps); the "type X" series of arXiv:2603.29973 in `typeX-series/`.

### Role of AI and human review

The mathematical proofs and all of the Lean code were produced by AI agents (Anthropic Claude:
Claude Fable 5.2 and Claude Opus 5.5) directed by the author, who chose the targets, ran the
agents and the checks, and is responsible for the submission. The proofs were audited by
separate AI referee agents. **No human expert has reviewed the proofs or the Lean code yet.**
Because Lean's kernel and Comparator check the proofs, what a reader must still check by eye is
that the statements in `Challenge.lean` match Sun's. See `../arxiv/process.md` for more on how
the work was done.

### Fidelity

No known mathematical divergence from Sun's statements. Presentation differences: the index
shift `k -> k + 1` described above; `HasSum` (which also asserts convergence) in place of
"sum = value"; `K` defined by its Dirichlet series with an explicit character rather than through
Mathlib's Dirichlet L-function API; `H^(2)_n` written as an explicit finite sum.

### Local checks run before submission

- `python3 scripts/check-lean-sources.py` (repository root): every `.lean` file uses `module`
  and has at most 10,000 lines.
- `lake build`, then `lake env lean Axioms.lean`: only `propext`, `Classical.choice`, `Quot.sound`.
- `./scripts/verify-comparator.sh` (`lake comparator`; Lean kernel, NanoDa, con-ron): "Your
  solution is okay!".
- `ruby scripts/validate-formalization.rb` and JSON-schema validation of `formalization.yaml`
  against the mathlib-initiative v0.4 schema.
