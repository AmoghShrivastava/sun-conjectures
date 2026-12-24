/-
Beta-type integrals on `[0,1]` (with and without a `log t` factor) and a
sum/integral interchange lemma for series of sign-definite functions.
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- `∫₀¹ t^m (1−t)^n dt = m! n! / (m+n+1)!` (Beta integral at integers). -/
theorem integral_pow_mul_one_sub_pow (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n
      = (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n + 1).factorial : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, add_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.factorial_succ]
    push_cast
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    simp
  | succ n ih =>
    have e : ∀ t : ℝ, t ^ m * (1 - t) ^ (n + 1) = t ^ m * (1 - t) ^ n - t ^ (m + 1) * (1 - t) ^ n := by
      intro t; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ih, ih]
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by ring, show m + 1 + n + 1 = (m + n + 1) + 1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    have : ((m + n + 1).factorial : ℝ) ≠ 0 := by positivity
    have : ((m : ℝ) + n + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem intervalIntegrable_cont_mul_log {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t => f t * log t) volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.continuousOn_mul hf.continuousOn

/-- `∫₀¹ t^m log t dt = −1/(m+1)²`. -/
theorem integral_pow_mul_log (m : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * log t = -1 / ((m : ℝ) + 1) ^ 2 := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hint : IntervalIntegrable (fun t : ℝ => t ^ m * log t) volume 0 1 :=
    intervalIntegrable_cont_mul_log (by fun_prop)
  have hcont : Continuous (fun t : ℝ => t ^ m * (t * log t) / ((m : ℝ) + 1) - t ^ (m + 1) / ((m : ℝ) + 1) ^ 2) := by
    have := Real.continuous_mul_log
    fun_prop
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => t ^ m * (t * log t) / ((m : ℝ) + 1) - t ^ (m + 1) / ((m : ℝ) + 1) ^ 2)
      (t ^ m * log t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
      simpa using hasDerivAt_pow (m + 1) t
    have h2 := (h1.mul (Real.hasDerivAt_log ht0)).div_const ((m : ℝ) + 1)
    have h3 := h1.div_const (((m : ℝ) + 1) ^ 2)
    have h4 := h2.sub h3
    refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    · push_cast
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hderiv hint]
  simp
  field_simp

/-- `∫₀¹ t^m (1−t)^n log t dt = −(m! n!/(m+n+1)!) (H_{m+n+1} − H_m)`. -/
theorem integral_pow_mul_one_sub_pow_mul_log (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n * log t
      = -((m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n + 1).factorial : ℝ))
          * ((harmonic (m + n + 1) : ℝ) - (harmonic m : ℝ)) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow_mul_log, add_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.factorial_succ, harmonic_succ]
    push_cast
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  | succ n ih =>
    have e : ∀ t : ℝ, t ^ m * (1 - t) ^ (n + 1) * log t
        = t ^ m * (1 - t) ^ n * log t - t ^ (m + 1) * (1 - t) ^ n * log t := by
      intro t; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (intervalIntegrable_cont_mul_log (by fun_prop))
      (intervalIntegrable_cont_mul_log (by fun_prop)), ih, ih]
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by ring, show m + 1 + n + 1 = (m + n + 1) + 1 by ring]
    simp only [Nat.factorial_succ, harmonic_succ]
    push_cast
    have : ((m + n + 1).factorial : ℝ) ≠ 0 := by positivity
    have : ((m : ℝ) + n + 1 + 1) ≠ 0 := by positivity
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- Interchange of sum and integral for a series `∑ c_n φ_n(t)` with `φ_n ≥ 0` on `(0,1]`
and `∑ |c_n| ∫ φ_n < ∞` (Fubini–Tonelli / dominated convergence), with pointwise limit `g`. -/
theorem hasSum_integral_of_nonneg (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hφ : ∀ n, ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ φ n t)
    (hint : ∀ n, IntervalIntegrable (φ n) volume 0 1)
    (hs : Summable fun n => |c n| * ∫ t in (0 : ℝ)..1, φ n t)
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => c n * φ n t) (g t)) :
    HasSum (fun n => c n * ∫ t in (0 : ℝ)..1, φ n t) (∫ t in (0 : ℝ)..1, g t) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  simp only [intervalIntegral.integral_of_le h01] at hs ⊢
  have hint' : ∀ n, IntegrableOn (φ n) (Ioc 0 1) volume := fun n =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp (hint n)
  have key := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun n t => c n * φ n t) (fun n => (hint' n).const_mul (c n)) (by
      refine hs.congr (fun n => ?_)
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ n t ht)])
  have e1 : ∀ n, ∫ t in Ioc (0 : ℝ) 1, c n * φ n t = c n * ∫ t in Ioc (0 : ℝ) 1, φ n t :=
    fun n => integral_const_mul _ _
  have e2 : ∫ t in Ioc (0 : ℝ) 1, ∑' n, c n * φ n t = ∫ t in Ioc (0 : ℝ) 1, g t := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => (hg t ht).tsum_eq)
  simp only [e1, e2] at key
  exact key

end Sun423
