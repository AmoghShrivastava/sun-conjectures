/-
`∫₀¹ log t / (1 + t) dt = −π²/12`, via termwise integration of the geometric series
and `∑ 1/n² = π²/6` (Mathlib's `hasSum_zeta_two`).
-/
module

public import Sun423.Integrals
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- `∑_{n ≥ 0} (−1)^{n+1}/(n+1)² = −π²/12`. -/
theorem hasSum_alternating_sq :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * (1 / ((n : ℝ) + 1) ^ 2)) (-π ^ 2 / 12) := by
  have hz := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have := hz.mul_left (1 / 4)
    convert this using 1
    · funext k; push_cast; ring
    · ring
  have hos : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hz.summable.comp_injective (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (i := fun k : ℕ => 2 * k + 1)
      (fun a b hab => by simpa using hab)
  have ho : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
    have h1 := hos.hasSum
    have h2 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) _ := HasSum.even_add_odd he h1
    have h3 := hz.unique h2
    have h4 : (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) = π ^ 2 / 8 := by linarith
    rw [h4] at h1
    exact h1
  have hg : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (1 / (n : ℝ) ^ 2)) (π ^ 2 / 24 + -(π ^ 2 / 8)) := by
    refine HasSum.even_add_odd ?_ ?_
    · convert he using 1
      funext k; simp [pow_mul]
    · convert ho.neg using 1
      funext k; simp [pow_succ, pow_mul]
  have hs := (hasSum_nat_add_iff' 1).mpr hg
  convert hs using 1
  · funext n; push_cast; ring
  · simp; ring

/-- `∫₀¹ log t / (1 + t) dt = −π²/12`. -/
theorem integral_log_div_one_add : ∫ t in (0 : ℝ)..1, log t / (1 + t) = -π ^ 2 / 12 := by
  have hI : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, -(t ^ n * log t) = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    rw [intervalIntegral.integral_neg, integral_pow_mul_log]
    ring
  have key := hasSum_integral_of_nonneg (fun n : ℕ => (-1 : ℝ) ^ (n + 1))
    (fun (n : ℕ) (t : ℝ) => -(t ^ n * log t)) (fun t => log t / (1 + t))
    (fun n t ht => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.1.le n)
      (Real.log_nonpos ht.1.le ht.2)))
    (fun n => (intervalIntegrable_cont_mul_log (f := fun t : ℝ => t ^ n) (by fun_prop)).neg)
    (by
      simp only [hI, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
      simpa using this)
    (fun t ht => by
      have hlt : |(-t)| < 1 := by rw [abs_neg, abs_of_pos ht.1]; exact ht.2
      have h := (hasSum_geometric_of_abs_lt_one hlt).mul_left (log t)
      convert h using 1
      · funext n; rw [neg_pow]; ring
      · rw [sub_neg_eq_add]; ring)
  simp only [hI] at key
  exact key.unique hasSum_alternating_sq

end Sun423
