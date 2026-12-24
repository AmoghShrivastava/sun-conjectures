/-
Sun's Conjecture 4.19 (eqs. (4.21), (4.22)), assembled from the pieces.
-/
module

public import Sun423.Piece419R
public import Sun423.Piece419E1
public import Sun423.Piece419E2
public import Sun423.Piece419E3

@[expose] public section

namespace Sun423
open Real

/-- **Sun's Conjecture 4.19** (both identities (4.21), (4.22)), unconditionally:
`∑_{k≥1} 9^{k−1}[(13k²−15k+2)(3H_{2k−1}−4H_{k−1}) + 12(4k−1)]/(k(3k−1)(3k−2)C(4k,k)) = 27K/4` and
`∑_{k≥1} 9^{k−1}[(13k²−15k+2)(8H_{4k−1}−9H_{2k−1}) − 160k + 84]/(k(3k−1)(3k−2)C(4k,k)) = 4π log 3/√3 − 93K/4`,
with `K = L(2,(·/3))` (`Kc`); the summation index `n` stands for `k = n + 1`. -/
theorem sun_conjecture_4_19 :
    HasSum term421 (27 / 4 * Kc) ∧ HasSum term422 (4 * π * log 3 / √3 - 93 / 4 * Kc) := by
  obtain ⟨h1, h2⟩ := piece419R
  have e1 := piece419E1
  have e2 := piece419E2
  have e3 := piece419E3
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
