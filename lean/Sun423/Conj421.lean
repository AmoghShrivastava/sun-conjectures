/-
Sun's Conjecture 4.21 (arXiv:2307.03086v10, eqs. (4.23), (4.24)):

  (4.23)  ∑_{k≥1} [(77k²−53k+10)(H_{2k−1}−H_{k−1}) − (209k²−113k+18)/(2k)]
                    / (k(3k−1)(3k−2)(−2)^k C(4k,k))  =  3 log² 2,
  (4.24)  ∑_{k≥1} [(77k²−53k+10)(2H_{4k−1}−H_{2k−1}−H_{k−1}) + 11k − 27 + 6/k]
                    / (k(3k−1)(3k−2)(−2)^k C(4k,k))  =  −π²/2.

The summands satisfy `term424 = −2·termA − term423` identically, so by `family_two`
(the case `T = 2` of the family `S(T) = 3 Li₂(1/T)`), (4.24) follows from (4.23).
Index `n` stands for `k = n + 1` throughout.
-/
module

public import Sun423.FamilyTwo

@[expose] public section

namespace Sun423
open Real

/-- Summand of (4.23). -/
noncomputable def term423 (n : ℕ) : ℝ :=
  (PA ((n : ℝ) + 1) * ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ))
      - (209 * ((n : ℝ) + 1) ^ 2 - 113 * ((n : ℝ) + 1) + 18) / (2 * ((n : ℝ) + 1)))
    / (((n : ℝ) + 1) * (3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2) * (-2 : ℝ) ^ (n + 1)
        * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ))

/-- Summand of (4.24). -/
noncomputable def term424 (n : ℕ) : ℝ :=
  (PA ((n : ℝ) + 1) * (2 * (harmonic (4 * n + 3) : ℝ) - (harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ))
      + 11 * ((n : ℝ) + 1) - 27 + 6 / ((n : ℝ) + 1))
    / (((n : ℝ) + 1) * (3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2) * (-2 : ℝ) ^ (n + 1)
        * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ))

theorem term424_eq (n : ℕ) : term424 n = -2 * termA n - term423 n := by
  unfold term424 term423 termA PA QA
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : (Nat.choose (4 * (n + 1)) (n + 1) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (by omega : n + 1 ≤ 4 * (n + 1))
    positivity
  have h2 : ((-2 : ℝ)) ^ (n + 1) ≠ 0 := by positivity
  have hk : (n : ℝ) + 1 ≠ 0 := by positivity
  have e1 : 3 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith
  have e2 : 3 * ((n : ℝ) + 1) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- (4.24) follows from (4.23). -/
theorem eq424_of_eq423 (h423 : HasSum term423 (3 * log 2 ^ 2)) :
    HasSum term424 (-(π ^ 2) / 2) := by
  have h := (family_two.mul_left (-2)).sub h423
  convert h using 1
  · funext n
    rw [term424_eq]
  · ring

/-- **Sun's Conjecture 4.21**, conditional on its first identity (4.23)
(the open hypothesis `h423`); the second identity (4.24) is then proved. -/
theorem sun_conjecture_4_21 (h423 : HasSum term423 (3 * log 2 ^ 2)) :
    HasSum term423 (3 * log 2 ^ 2) ∧ HasSum term424 (-(π ^ 2) / 2) :=
  ⟨h423, eq424_of_eq423 h423⟩

end Sun423
