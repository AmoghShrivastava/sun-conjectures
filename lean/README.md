# Lean 4 formalisation

Lean 4 + Mathlib proofs of Z.-W. Sun's conjectures from this repository.

| Result | Status |
|---|---|
| Conjecture 4.23 (`= -pi^2/4`) | **Formally verified** (`Sun423.sun_conjecture_4_23`) |
| Conjecture 4.21 (`= 3 log^2 2`, `= -pi^2/2`) | **Formally verified** (`Sun423.sun_conjecture_4_21_full`) |
| Conjecture 4.19 (`= 27K/4`, `= 4 pi log 3/sqrt 3 - 93K/4`, `K = L(2,(./3))`) | **Formally verified** (`Sun423.sun_conjecture_4_19`) |
| Conjecture 4.3(i) (`= pi^2/6`) | **Formally verified** (`Sun423.sun_conjecture_4_3_i`) |

"Formally verified" means: the theorem is stated with Mathlib's `HasSum`, `harmonic`, `Nat.choose` and
`Real.pi`, the project compiles with no `sorry`, and `#print axioms` lists only the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (no extra axioms, no `native_decide`, no hypotheses).
See `STATUS.txt` for the exact statements, index conventions and proof routes.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`.

    lake exe cache get
    lake build
    lake env lean Axioms.lean   # prints the axioms used by each main theorem
