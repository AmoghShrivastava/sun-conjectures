# Lean 4 formalisation

Lean 4 + Mathlib proofs of Z.-W. Sun's conjectures from this repository.

| Result | Status |
|---|---|
| Conjecture 4.23 (`= -pi^2/4`) | **Formally verified**: no `sorry`, no extra axioms, no hypotheses (`Sun423.sun_conjecture_4_23`, `..._explicit`) |
| Conjecture 4.21 (`= 3 log^2 2`, `= -pi^2/2`) | **Formally verified**: no `sorry`, no extra axioms, no hypotheses (`Sun423.sun_conjecture_4_21_full`) |
| Conjecture 4.19 | **Partial**: proved *assuming* one named analytic hypothesis (`Sun423.sun_conjecture_4_19_of`, hypothesis `Hyp419E3`: the paper's Lemma B-dilog, a dilogarithm evaluation). Not yet formally verified. |
| Conjecture 4.3(i) | not yet formalised |

See `STATUS.txt` for details, the proof route and the `#print axioms` output.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`.

    lake exe cache get
    lake build
    lake env lean Axioms.lean   # prints the axioms used
