module

public import Sun423.Eq423Defs
public import Sun423.LogTwo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Sun423
open MeasureTheory Set Real Filter Topology

private noncomputable def K1 (t : ℝ) : ℝ :=
  log (1 + t ^ 2) / 2 * (3 / t + t / (1 + t ^ 2) - 8 * t / (1 + 2 * t ^ 2))
private noncomputable def K2 (t : ℝ) : ℝ := arctan t / (1 + t ^ 2)

private lemma K2_facts : IntegrableOn K2 (Ioi 0) ∧ ∫ t in Ioi (0:ℝ), K2 t = π ^ 2 / 8 := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t => arctan t ^ 2 / 2) (K2 x) x := by
    intro x _
    have := ((hasDerivAt_arctan x).pow 2).div_const 2
    convert this using 1
    simp only [K2]
    field_simp
    ring
  have hc : ContinuousWithinAt (fun t => arctan t ^ 2 / 2) (Ici 0) 0 :=
    ((continuous_arctan.pow 2).div_const 2).continuousWithinAt
  have hpos : ∀ x ∈ Ioi (0:ℝ), 0 ≤ K2 x := fun x hx =>
    div_nonneg (arctan_nonneg.mpr (le_of_lt hx)) (by positivity)
  have ht : Tendsto (fun t => arctan t ^ 2 / 2) atTop (𝓝 ((π / 2) ^ 2 / 2)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).pow 2).div_const 2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hpos ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hpos ht]
  simp
  ring

private noncomputable def gD (s : ℝ) : ℝ := 3 / 4 * (-log s / (1 - s)) + log s / (2 - s)

private lemma hasDerivAt_fD (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 / (1 + t ^ 2)) (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
  have hne : (1 + x ^ 2) ≠ 0 := by positivity
  convert (hasDerivAt_const x (1:ℝ)).div h1 hne using 1
  ring

private lemma image_fD : (fun t : ℝ => 1 / (1 + t ^ 2)) '' Ioi 0 = Ioo 0 1 := by
  ext y
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith
  · rintro ⟨hy0, hy1⟩
    have hpos : 0 < 1 / y - 1 := by
      rw [sub_pos, lt_div_iff₀ hy0]; linarith
    refine ⟨√(1 / y - 1), Real.sqrt_pos.mpr hpos, ?_⟩
    rw [Real.sq_sqrt hpos.le]
    field_simp
    ring

private lemma injOn_fD : InjOn (fun t : ℝ => 1 / (1 + t ^ 2)) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (1 + a ^ 2) ≠ 0 := by positivity
  have hb' : (1 + b ^ 2) ≠ 0 := by positivity
  simp only [mem_Ioi] at ha hb
  simp only at hab
  field_simp at hab
  nlinarith

private lemma pt_fD (t : ℝ) (ht : 0 < t) :
    |(-(2 * t) / (1 + t ^ 2) ^ 2)| • gD (1 / (1 + t ^ 2)) = K1 t := by
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have h2 : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have h3 : t ≠ 0 := ht.ne'
  simp only [smul_eq_mul, gD, K1]
  rw [abs_of_neg (by apply div_neg_of_neg_of_pos <;> [linarith; positivity]),
    one_div, Real.log_inv,
    show 1 - (1 + t ^ 2)⁻¹ = t ^ 2 / (1 + t ^ 2) by field_simp; ring,
    show 2 - (1 + t ^ 2)⁻¹ = (1 + 2 * t ^ 2) / (1 + t ^ 2) by field_simp; ring]
  field_simp
  ring

private lemma ii1 : IntervalIntegrable (fun s : ℝ => -log s / (1 - s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hb : IntegrableOn (fun s : ℝ => 1 - log s) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
  refine hb.mono' ((measurable_log.neg.div (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
  rcases hs.2.lt_or_eq with h | h
  · have hs0 : 0 < s := hs.1
    have hl : log s ≤ 0 := Real.log_nonpos hs0.le hs.2
    have h1s : 0 < 1 - s := by linarith
    have hsl : s - 1 ≤ s * log s := by
      have h := one_sub_inv_le_log_of_pos hs0
      have := mul_le_mul_of_nonneg_left h hs0.le
      rwa [mul_sub, mul_inv_cancel₀ hs0.ne', mul_one] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) h1s.le), div_le_iff₀ h1s]
    nlinarith
  · subst h
    simp

private lemma ii2 : IntervalIntegrable (fun s : ℝ => log s / (2 - s)) volume 0 1 := by
  have hc : ContinuousOn (fun x : ℝ => 1 / (2 - x)) (Icc 0 1) := by
    refine ContinuousOn.div (f := fun _ => (1:ℝ)) (g := fun x : ℝ => 2 - x) continuousOn_const
      (continuous_const.sub continuous_id).continuousOn (fun x hx => ?_)
    have := hx.2
    show (2:ℝ) - x ≠ 0
    linarith
  have h := IntervalIntegrable.continuousOn_mul (f := log) (g := fun x : ℝ => 1 / (2 - x))
    (a := 0) (b := 1) intervalIntegral.intervalIntegrable_log' (by
      rw [uIcc_of_le zero_le_one]
      exact hc)
  refine h.congr (fun x _ => ?_)
  ring

private lemma I1 : ∫ s in (0:ℝ)..1, -log s / (1 - s) = π ^ 2 / 6 := by
  have hI : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, -(t ^ n * log t) = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    rw [intervalIntegral.integral_neg, integral_pow_mul_log]
    ring
  have key := hasSum_integral_of_nonneg (fun _ : ℕ => (1 : ℝ))
    (fun (n : ℕ) (t : ℝ) => -(t ^ n * log t)) (fun t => -log t / (1 - t))
    (fun n t ht => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.1.le n)
      (Real.log_nonpos ht.1.le ht.2)))
    (fun n => (intervalIntegrable_cont_mul_log (f := fun t : ℝ => t ^ n) (by fun_prop)).neg)
    (by
      simp only [hI, abs_one, one_mul]
      have := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
      simpa using this)
    (fun t ht => by
      have h := (hasSum_geometric_of_lt_one ht.1.le ht.2).mul_left (-log t)
      convert h using 1
      · funext n; ring
      · ring)
  simp only [hI, one_mul] at key
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    convert this using 1
    · funext n; push_cast; ring
    · simp
  exact key.unique hz

private lemma K1_facts : IntegrableOn K1 (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), K1 t = (π ^ 2 / 6 + 2 * log 2 ^ 2) / 4 := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => 1 / (1 + t ^ 2))
      (-(2 * x) / (1 + x ^ 2) ^ 2) (Ioi 0) x := fun x _ => (hasDerivAt_fD x).hasDerivWithinAt
  have hcongr : EqOn (fun x => |(-(2 * x) / (1 + x ^ 2) ^ 2)| • gD (1 / (1 + x ^ 2))) K1 (Ioi 0) :=
    fun x hx => pt_fD x hx
  have hgi : IntervalIntegrable gD volume 0 1 := (ii1.const_mul (3/4)).add ii2
  have hgI : IntegrableOn gD (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hgi).mono_set Ioo_subset_Ioc_self
  constructor
  · have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd injOn_fD gD).mp
      (by rw [image_fD]; exact hgI)
    exact this.congr_fun hcongr measurableSet_Ioi
  · have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd injOn_fD gD
    rw [image_fD, setIntegral_congr_fun measurableSet_Ioi hcongr] at hcv
    rw [← hcv, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    unfold gD
    rw [intervalIntegral.integral_add (ii1.const_mul (3/4)) ii2, intervalIntegral.integral_const_mul,
      I1, integral_log_div_two_sub]
    ring

/-- Piece D. -/
theorem pieceD : IntegrableOn KA (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), KA t = (π ^ 2 / 6 + 2 * log 2 ^ 2) / 4 + π ^ 2 / 8 := by
  have hKA : KA = fun t => K1 t + K2 t := rfl
  obtain ⟨i1, e1⟩ := K1_facts
  obtain ⟨i2, e2⟩ := K2_facts
  rw [hKA]
  exact ⟨i1.add i2, by rw [integral_add i1 i2, e1, e2]⟩

end Sun423
