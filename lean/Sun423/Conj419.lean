/-
Sun's Conjecture 4.19 (eqs. (4.21), (4.22)), assembled from the pieces.
-/
import Sun423.Piece419R
import Sun423.Piece419E1
import Sun423.Piece419E2

namespace Sun423
open Real

/-- Open hypothesis E3 (paper Lemma B-dilog): `3X₀ + X₁ = 4λ/3 − 4c₁/3`. -/
def Hyp419E3 : Prop := 3 * IX0 + IM9 = 8 / (3 * √3) * (π * log 3) - 2 * Kc

/-- **Sun's Conjecture 4.19**, conditional on the one open hypothesis `Hyp419E3`. -/
theorem sun_conjecture_4_19_of (e3 : Hyp419E3) :
    HasSum term421 (27 / 4 * Kc) ∧ HasSum term422 (4 * π * log 3 / √3 - 93 / 4 * Kc) := by
  obtain ⟨h1, h2⟩ := piece419R
  have e1 := piece419E1
  have e2 := piece419E2
  unfold Hyp419E3 at e3
  have hs : (√3 : ℝ) ≠ 0 := by positivity
  have ex : IX0 = (8 / (3 * √3) * (π * log 3) - 2 * Kc - IM9) / 3 := by linarith
  constructor
  · convert h1 using 1
    rw [e2, e1, ex]
    field_simp
    ring
  · convert h2 using 1
    rw [e2, e1, ex]
    field_simp
    ring

end Sun423
