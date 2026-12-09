# Lean 4 formalisation

Lean 4 + Mathlib proofs of Z.-W. Sun's conjectures from this repository.

| Result | Status |
|---|---|
| Conjecture 4.23 (`= -pi^2/4`) | **Formally verified**: no `sorry`, no extra axioms, no hypotheses (`Sun423.sun_conjecture_4_23`, `..._explicit`) |
| Conjecture 4.21 (`= 3 log^2 2`, `= -pi^2/2`) | **Formally verified**: no `sorry`, no extra axioms, no hypotheses (`Sun423.sun_conjecture_4_21_full`) |
| Conjecture 4.19 (`= 27K/4`, `= 4 pi log 3/sqrt 3 - 93K/4`, `K = L(2,(./3))`) | **Formally verified**: no `sorry`, no extra axioms, no hypotheses (`Sun423.sun_conjecture_4_19`) |
| Conjecture 4.3(i) (`= pi^2/6`) | **Partial**: proved *assuming* one named hypothesis (`Sun423.sun_conjecture_4_3_i_of`, hypothesis `Hyp48B`: series = −Q(ν)). Not yet formally verified. |

See `STATUS.txt` for details, the proof route and the `#print axioms` output.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`.

    lake exe cache get
    lake build
    lake env lean Axioms.lean   # prints the axioms used
