/-
`∫₀¹ log t / (2 − t) dt = (log 2)²/2 − π²/12`  (i.e. `−Li₂(1/2)`), by the substitution
`t = 2s/(1+s)`, which turns the integrand into `(log 2 + log s − log(1+s))/(1+s)`.
-/
module

public import Sun423.Zeta
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

private lemma hasDerivAt_frac (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => 2 * s / (1 + s)) (2 / (1 + x) ^ 2) x := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hne : (1 + x) ≠ 0 := by linarith
  convert h1.div h2 hne using 1
  field_simp
  ring

private lemma image_frac : (fun s : ℝ => 2 * s / (1 + s)) '' Ioc 0 1 = Ioc 0 1 := by
  ext y
  simp only [mem_image, mem_Ioc]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  · rintro ⟨hy0, hy1⟩
    have h2 : (2 - y) ≠ 0 := by linarith
    refine ⟨y / (2 - y), ⟨div_pos hy0 (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · have h3 : (2 - y + y) ≠ 0 := by linarith
      rw [show 1 + y / (2 - y) = 2 / (2 - y) by field_simp; ring]
      field_simp

private lemma injOn_frac : InjOn (fun s : ℝ => 2 * s / (1 + s)) (Ioc 0 1) := by
  intro a ha b hb hab
  have ha' : (1 + a) ≠ 0 := by linarith [ha.1]
  have hb' : (1 + b) ≠ 0 := by linarith [hb.1]
  simp only at hab
  field_simp at hab
  nlinarith

private lemma co1 : ContinuousOn (fun x : ℝ => 1 + x) (Icc 0 1) :=
  (continuous_const.add continuous_id).continuousOn

private lemma ne1 : ∀ x ∈ Icc (0 : ℝ) 1, (1 + x) ≠ 0 := fun x hx => by linarith [hx.1]

private lemma coInv (c : ℝ) : ContinuousOn (fun x : ℝ => c / (1 + x)) (Icc 0 1) :=
  continuousOn_const.div co1 ne1

private lemma coLogDiv : ContinuousOn (fun x : ℝ => log (1 + x) / (1 + x)) (Icc 0 1) :=
  (co1.log ne1).div co1 ne1

private lemma integral_log_one_add_div :
    ∫ x in (0 : ℝ)..1, log (1 + x) / (1 + x) = log 2 ^ 2 / 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => log (1 + x) ^ 2 / 2) (log (1 + x) / (1 + x)) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hne : (1 + x) ≠ 0 := by linarith [hx.1]
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have := ((h2.log hne).pow 2).div_const 2
    convert this using 1
    field_simp
    ring
  have hc : ContinuousOn (fun x : ℝ => log (1 + x) / (1 + x)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact coLogDiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num

private lemma integral_log_two_div :
    ∫ x in (0 : ℝ)..1, log 2 / (1 + x) = log 2 ^ 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => log 2 * log (1 + x)) (log 2 / (1 + x)) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hne : (1 + x) ≠ 0 := by linarith [hx.1]
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have := (h2.log hne).const_mul (log 2)
    convert this using 1
    field_simp
  have hc : ContinuousOn (fun x : ℝ => log 2 / (1 + x)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact coInv _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num
  ring

/-- `∫₀¹ log t / (2 − t) dt = (log 2)²/2 − π²/12`. -/
theorem integral_log_div_two_sub :
    ∫ t in (0 : ℝ)..1, log t / (2 - t) = log 2 ^ 2 / 2 - π ^ 2 / 12 := by
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioc (0 : ℝ) 1)
    (f := fun s : ℝ => 2 * s / (1 + s)) (f' := fun s : ℝ => 2 / (1 + s) ^ 2) measurableSet_Ioc
    (fun x hx => (hasDerivAt_frac x hx.1).hasDerivWithinAt) injOn_frac (fun t : ℝ => log t / (2 - t))
  rw [image_frac] at hcv
  rw [intervalIntegral.integral_of_le zero_le_one, hcv]
  have hpt : ∫ x in Ioc (0 : ℝ) 1, |2 / (1 + x) ^ 2| • (log (2 * x / (1 + x)) / (2 - 2 * x / (1 + x)))
      = ∫ x in Ioc (0 : ℝ) 1, (log 2 / (1 + x) + log x / (1 + x) - log (1 + x) / (1 + x)) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have hne : (1 + x) ≠ 0 := by linarith
    simp only [smul_eq_mul]
    rw [abs_of_pos (by positivity), log_div (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),
      show 2 - 2 * x / (1 + x) = 2 / (1 + x) by field_simp; ring]
    field_simp
  rw [hpt, ← intervalIntegral.integral_of_le zero_le_one]
  have i1 : IntervalIntegrable (fun x : ℝ => log 2 / (1 + x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact coInv _
  have i2 : IntervalIntegrable (fun x : ℝ => log x / (1 + x)) volume 0 1 := by
    have h := IntervalIntegrable.continuousOn_mul (f := log) (g := fun x : ℝ => 1 / (1 + x))
      (a := 0) (b := 1) intervalIntegral.intervalIntegrable_log' (by
        rw [uIcc_of_le zero_le_one]; exact coInv 1)
    refine h.congr (fun x _ => ?_)
    ring
  have i3 : IntervalIntegrable (fun x : ℝ => log (1 + x) / (1 + x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact coLogDiv
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    integral_log_two_div, integral_log_div_one_add, integral_log_one_add_div]
  ring

end Sun423
