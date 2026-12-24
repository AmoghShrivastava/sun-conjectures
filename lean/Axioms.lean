module

import all Solution
import all Sun423

/-!
Prints the axioms used by every compared theorem of `Solution.lean` and by the main theorems
of the development. Run with `lake env lean Axioms.lean` after `lake build`.
Expected output for each: `[propext, Classical.choice, Quot.sound]`.
-/

-- The six compared theorems (Palomar `comparator.json`).
#print axioms SunConjectures.conjecture_4_23
#print axioms SunConjectures.conjecture_4_21_eq_4_23
#print axioms SunConjectures.conjecture_4_21_eq_4_24
#print axioms SunConjectures.conjecture_4_19_eq_4_21
#print axioms SunConjectures.conjecture_4_19_eq_4_22
#print axioms SunConjectures.conjecture_4_3_i_eq_4_8

-- Main theorems of the development.
#print axioms Sun423.sun_conjecture_4_23
#print axioms Sun423.sun_conjecture_4_23_tsum
#print axioms Sun423.sun_conjecture_4_23_explicit
#print axioms Sun423.integral_log_div_two_sub
#print axioms Sun423.family_two
#print axioms Sun423.eq424_of_eq423
#print axioms Sun423.sun_conjecture_4_21
#print axioms Sun423.eq423
#print axioms Sun423.sun_conjecture_4_21_full
#print axioms Sun423.piece419R
#print axioms Sun423.piece419E1
#print axioms Sun423.sun_conjecture_4_19
#print axioms Sun423.piece419E2
#print axioms Sun423.piece419E3
#print axioms Sun423.piece48A
#print axioms Sun423.piece48C
#print axioms Sun423.sun_conjecture_4_3_i
#print axioms Sun423.piece48B
