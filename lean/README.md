# Lean 4 formalisation

Lean 4 + Mathlib proofs of Z.-W. Sun's conjectures from this repository.

| Result | Status |
|---|---|
| Conjecture 4.23 (`= -pi^2/4`) | **Formally verified**: no `sorry`, no extra axioms, no hypotheses (`Sun423.sun_conjecture_4_23`, `..._explicit`) |
| Conjecture 4.21 | **Partial**: eq. (4.24) proved *assuming* eq. (4.23) (`Sun423.sun_conjecture_4_21`, one open hypothesis `h423`). Eq. (4.23) itself is not yet formalised. The `T = 2` case of the family `S(T) = 3 Li_2(1/T)` used for this is fully proved (`Sun423.family_two`). |
| Conjectures 4.19, 4.3(i) | not yet formalised |

See `STATUS.txt` for details, the proof route and the `#print axioms` output.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`.

    lake exe cache get
    lake build
    lake env lean Axioms.lean   # prints the axioms used
