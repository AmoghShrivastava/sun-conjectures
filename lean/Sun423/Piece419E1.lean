module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.PSeries
public import Sun423.Eq419Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- `S(φ) = ∫₀^φ log sin t`. -/
private noncomputable def SS (φ : ℝ) : ℝ := ∫ t in (0 : ℝ)..φ, log (sin t)

private lemma ii_logsin (a b : ℝ) : IntervalIntegrable (fun t => log (sin t)) volume a b :=
  intervalIntegrable_log_sin

private lemma ii_logcos (a b : ℝ) : IntervalIntegrable (fun t => log (cos t)) volume a b :=
  intervalIntegrable_log_cos

private lemma SS_half_pi : SS (π / 2) = -log 2 * π / 2 := integral_log_sin_zero_pi_div_two

private lemma SS_cont : Continuous SS :=
  intervalIntegral.continuous_primitive (fun a b => ii_logsin a b) 0

private lemma SS_deriv {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : HasDerivAt SS (log (sin φ)) φ := by
  apply intervalIntegral.integral_hasDerivAt_right (ii_logsin 0 φ)
  · exact ((measurable_log.comp measurable_sin).stronglyMeasurable).stronglyMeasurableAtFilter
  · have : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
    exact (continuous_sin.continuousAt).log this

/-- Duplication. -/
private lemma SS_dup {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < π / 2) :
    SS (2 * φ) = 2 * φ * log 2 + 2 * SS φ + 2 * (SS (π / 2) - SS (π / 2 - φ)) := by
  have e1 : SS (2 * φ) = 2 * ∫ x in (0:ℝ)..φ, log (sin (2 * x)) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => log (sin x)) two_ne_zero]
    simp [SS, smul_eq_mul]
  have e2 : ∫ x in (0:ℝ)..φ, log (sin (2 * x))
      = ∫ x in (0:ℝ)..φ, (log 2 + log (sin x) + log (cos x)) := by
    rw [intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le h0]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
    simp only
    rw [sin_two_mul, log_mul (by positivity) hc.ne', log_mul (by norm_num) hs.ne']
  have e3 : ∫ x in (0:ℝ)..φ, log (cos x) = SS (π / 2) - SS (π / 2 - φ) := by
    have : (fun x => log (cos x)) = fun x => log (sin (π / 2 - x)) := by
      funext x; rw [sin_pi_div_two_sub]
    rw [this, intervalIntegral.integral_comp_sub_left (fun x => log (sin x)), sub_zero, SS, SS,
      intervalIntegral.integral_interval_sub_left (ii_logsin _ _) (ii_logsin _ _)]
  rw [e1, e2, intervalIntegral.integral_add, intervalIntegral.integral_add, e3,
    intervalIntegral.integral_const]
  · simp [SS]; ring
  · exact intervalIntegrable_const
  · exact ii_logsin _ _
  · exact intervalIntegrable_const.add (ii_logsin _ _)
  · exact ii_logcos _ _

private lemma one_add_pos (x : ℝ) : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1/2)]

private lemma int_phi (n : ℕ) :
    ∫ x in (0:ℝ)..1, (-(x ^ (3 * n) * (1 - x))) * log x
      = 1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2 := by
  have h : (fun x : ℝ => (-(x ^ (3 * n) * (1 - x))) * log x)
      = fun x => x ^ (3 * n + 1) * log x - x ^ (3 * n) * log x := by
    funext x; ring
  rw [h, intervalIntegral.integral_sub (intervalIntegrable_cont_mul_log (by fun_prop))
    (intervalIntegrable_cont_mul_log (by fun_prop)), integral_pow_mul_log, integral_pow_mul_log]
  push_cast
  ring

private lemma Kc_integral : Kc = -∫ x in (0:ℝ)..1, log x / (1 + x + x ^ 2) := by
  have key := hasSum_integral_of_nonneg (fun _ => 1) (fun n x => (-(x ^ (3 * n) * (1 - x))) * log x)
    (fun x => -(log x / (1 + x + x ^ 2)))
    (by
      intro n t ht
      have : log t ≤ 0 := log_nonpos ht.1.le ht.2
      have : 0 ≤ t ^ (3 * n) * (1 - t) := mul_nonneg (pow_nonneg ht.1.le _) (by linarith [ht.2])
      nlinarith)
    (fun n => intervalIntegrable_cont_mul_log (by fun_prop))
    (by
      simp only [abs_one, one_mul, int_phi]
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
        ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
      · have h1 : (0:ℝ) < 3 * n + 1 := by positivity
        have h2 : (3 * (n:ℝ) + 1) ^ 2 ≤ (3 * n + 2) ^ 2 := by nlinarith
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) h2
      · have h1 : (0:ℝ) < 3 * n + 1 := by positivity
        push_cast
        have h2 : ((n:ℝ) + 1) ^ 2 ≤ (3 * n + 1) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by positivity) h2
        have : 0 ≤ 1 / (3 * (n:ℝ) + 2) ^ 2 := by positivity
        linarith)
    (by
      intro x hx
      have hx3 : x ^ 3 < 1 := pow_lt_one₀ hx.1.le hx.2 (by norm_num)
      have hg := (hasSum_geometric_of_lt_one (pow_nonneg hx.1.le 3) hx3).mul_left
        (-(1 - x) * log x)
      convert hg using 1
      · funext n; rw [pow_mul]; ring
      · have h1 : 1 - x ^ 3 ≠ 0 := by linarith
        have h2 := one_add_pos x
        field_simp
        ring)
  simp only [one_mul, int_phi] at key
  rw [Kc, key.tsum_eq, intervalIntegral.integral_neg]

private noncomputable def psi (x : ℝ) : ℝ := arctan ((2 * x + 1) / √3)

private lemma sqrt3_pos : (0:ℝ) < √3 := by positivity
private lemma sqrt3_sq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma psi_sin (x : ℝ) : sin (psi x - π / 6) = x * cos (psi x) := by
  have h3 := sqrt3_pos
  have h3' := sqrt3_sq
  unfold psi
  rw [sin_sub, sin_arctan, cos_arctan, cos_pi_div_six, sin_pi_div_six]
  have hr : 0 < √(1 + ((2 * x + 1) / √3) ^ 2) := by positivity
  field_simp
  ring

private lemma psi_cos_pos (x : ℝ) : 0 < cos (psi x) := cos_arctan_pos _

private lemma psi_g {x : ℝ} (hx : 0 < x) :
    log (sin (psi x - π / 6)) - log (cos (psi x)) = log x := by
  rw [psi_sin, log_mul hx.ne' (psi_cos_pos x).ne']; ring

private lemma psi_deriv (x : ℝ) : HasDerivAt psi (√3 / 2 / (1 + x + x ^ 2)) x := by
  have h3 := sqrt3_pos
  have h3' := sqrt3_sq
  have hd : HasDerivAt (fun x : ℝ => (2 * x + 1) / √3) (2 / √3) x := by
    have := ((hasDerivAt_id x).const_mul 2).add_const 1 |>.div_const (√3)
    simpa using this
  have := hd.arctan
  unfold psi
  convert this using 1
  have h1 := one_add_pos x
  field_simp
  linear_combination h3'

private lemma psi_zero : psi 0 = π / 6 := by
  unfold psi; rw [show (2 * (0:ℝ) + 1) / √3 = (√3)⁻¹ by ring, arctan_inv_sqrt_three]

private lemma psi_one : psi 1 = π / 3 := by
  unfold psi
  have h3 := sqrt3_pos
  rw [show (2 * (1:ℝ) + 1) / √3 = √3 by
    field_simp; rw [sqrt3_sq]; norm_num, arctan_sqrt_three]

private lemma psi_mono {x y : ℝ} (h : x ≤ y) : psi x ≤ psi y := by
  unfold psi
  apply arctan_strictMono.monotone
  have h3 := sqrt3_pos
  gcongr

private lemma ii_g : IntervalIntegrable (fun φ => log (sin (φ - π / 6)) - log (cos φ)) volume
    (π / 6) (π / 3) := by
  have h := (ii_logsin 0 (π / 6)).comp_sub_right (π / 6)
  rw [zero_add, show π / 6 + π / 6 = π / 3 by ring] at h
  exact h.sub (ii_logcos _ _)

private lemma K_subst : ∫ φ in (π / 6)..(π / 3), (log (sin (φ - π / 6)) - log (cos φ))
    = √3 / 2 * ∫ x in (0:ℝ)..1, log x / (1 + x + x ^ 2) := by
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have key := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := 1) (f := psi)
    (f' := fun x => √3 / 2 / (1 + x + x ^ 2))
    (g := fun φ => log (sin (φ - π / 6)) - log (cos φ))
    (fun x _ => (psi_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (psi_deriv x).hasDerivWithinAt)
    (by
      rintro _ ⟨x, hx, rfl⟩
      simp only [min_eq_left h01, max_eq_right h01] at hx
      apply ContinuousAt.continuousWithinAt
      have h1 : sin (psi x - π / 6) ≠ 0 := by
        rw [psi_sin]; exact mul_ne_zero hx.1.ne' (psi_cos_pos x).ne'
      exact ((continuous_sin.comp (continuous_id.sub continuous_const)).continuousAt.log h1).sub
        (continuous_cos.continuousAt.log (psi_cos_pos x).ne'))
    (by
      apply IntegrableOn.mono_set ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (by linarith [pi_pos])).mp ii_g)
      rintro _ ⟨x, hx, rfl⟩
      rw [uIcc_of_le h01] at hx
      constructor
      · rw [← psi_zero]; exact psi_mono hx.1
      · rw [← psi_one]; exact psi_mono hx.2)
    (by
      rw [uIcc_of_le h01, integrableOn_Icc_iff_integrableOn_Ioc]
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp
        (intervalIntegrable_cont_mul_log (f := fun x => √3 / 2 / (1 + x + x ^ 2))
          (continuous_const.div (by fun_prop) (fun x => (one_add_pos x).ne')))
      refine this.congr_fun (fun x hx => ?_) measurableSet_Ioc
      simp only [Function.comp, psi_g hx.1]
      ring)
  rw [psi_zero, psi_one] at key
  rw [← key, intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [Function.comp, psi_g hx.1]
  ring

/-- `2S(π/6) − S(π/3) = −(√3/2) K`. -/
private lemma SS_K : 2 * SS (π / 6) - SS (π / 3) = -(√3 / 2) * Kc := by
  have e := K_subst
  have hi := (ii_logsin 0 (π / 6)).comp_sub_right (π / 6)
  rw [zero_add, show π / 6 + π / 6 = π / 3 by ring] at hi
  rw [intervalIntegral.integral_sub hi (ii_logcos _ _)] at e
  rw [intervalIntegral.integral_comp_sub_right (fun x => log (sin x)), sub_self,
    show π / 3 - π / 6 = π / 6 by ring] at e
  have e2 : ∫ x in (π / 6)..(π / 3), log (cos x) = SS (π / 3) - SS (π / 6) := by
    have : (fun x => log (cos x)) = fun x => log (sin (π / 2 - x)) := by
      funext x; rw [sin_pi_div_two_sub]
    rw [this, intervalIntegral.integral_comp_sub_left (fun x => log (sin x)),
      show π / 2 - π / 3 = π / 6 by ring, show π / 2 - π / 6 = π / 3 by ring, SS, SS,
      intervalIntegral.integral_interval_sub_left (ii_logsin _ _) (ii_logsin _ _)]
  rw [e2] at e
  have e3 : SS (π / 6) = ∫ x in (0:ℝ)..(π / 6), log (sin x) := rfl
  rw [Kc_integral]
  linarith

/-- `S(2π/3) = (√3/4) K − (2π/3) log 2`, i.e. `F(2π/3) = (√3/4) K`. -/
private lemma SS_two_pi_div_three : SS (2 * π / 3) = √3 / 4 * Kc - 2 * π / 3 * log 2 := by
  have hp := pi_pos
  have d1 := SS_dup (φ := π / 6) (by positivity) (by linarith)
  have d2 := SS_dup (φ := π / 3) (by positivity) (by linarith)
  rw [show 2 * (π / 6) = π / 3 by ring, show π / 2 - π / 6 = π / 3 by ring] at d1
  rw [show 2 * (π / 3) = 2 * π / 3 by ring, show π / 2 - π / 3 = π / 6 by ring] at d2
  have k := SS_K
  rw [SS_half_pi] at d1 d2
  linarith

/-! ### The angle `ϑ(m) = arg Φ(m)` -/

private lemma q_pos (m : ℝ) : 0 < 1 - 9 * mu m := by
  unfold mu
  nlinarith [mul_nonneg (sq_nonneg (m - 3/4)) (add_nonneg (sq_nonneg (m + 1/4))
    (by norm_num : (0:ℝ) ≤ 1/8))]

private lemma q_ident (m : ℝ) :
    1 - 9 * mu m = 9 * (m ^ 2 - m / 2 - 1 / 6) ^ 2 + 3 / 4 * (1 - m) ^ 2 := by
  unfold mu; ring

private noncomputable def xx (m : ℝ) : ℝ := 3 * (m ^ 2 - m / 2 - 1 / 6) / √(1 - 9 * mu m)
private noncomputable def th (m : ℝ) : ℝ := arccos (xx m)

private lemma xx_cont : Continuous xx := by
  unfold xx
  have h1 : Continuous (fun m : ℝ => 3 * (m ^ 2 - m / 2 - 1 / 6)) := by fun_prop
  have h2 : Continuous (fun m : ℝ => √(1 - 9 * mu m)) := by unfold mu; fun_prop
  exact h1.div h2 (fun m => (Real.sqrt_pos.mpr (q_pos m)).ne')

private lemma th_cont : Continuous th := continuous_arccos.comp xx_cont

private lemma th_zero : th 0 = 2 * π / 3 := by
  unfold th xx mu
  norm_num
  rw [arccos_neg, ← cos_pi_div_three,
    arccos_cos (by positivity) (by linarith [pi_pos])]
  ring

private lemma th_one : th 1 = 0 := by
  unfold th xx mu
  norm_num

private lemma sqrt_one_sub_xx {m : ℝ} (hm : m < 1) :
    √(1 - xx m ^ 2) = √3 * (1 - m) / (2 * √(1 - 9 * mu m)) := by
  have hq := q_pos m
  have hs : 0 < √(1 - 9 * mu m) := Real.sqrt_pos.mpr hq
  have hs2 : √(1 - 9 * mu m) ^ 2 = 1 - 9 * mu m := Real.sq_sqrt hq.le
  have h3 := sqrt3_pos
  have h3' := sqrt3_sq
  have hpos : 0 ≤ √3 * (1 - m) / (2 * √(1 - 9 * mu m)) := by
    apply div_nonneg (mul_nonneg h3.le (by linarith)) (by positivity)
  rw [← Real.sqrt_sq hpos]
  congr 1
  rw [div_pow, mul_pow, mul_pow, h3', hs2, xx, div_pow, hs2]
  have := hq.ne'
  field_simp
  unfold mu
  ring

private lemma xx_sq_lt {m : ℝ} (hm : m < 1) : xx m ^ 2 < 1 := by
  have h := sqrt_one_sub_xx hm
  have hq := q_pos m
  have hs : 0 < √(1 - 9 * mu m) := Real.sqrt_pos.mpr hq
  have : 0 < √(1 - xx m ^ 2) := by
    rw [h]; apply div_pos (mul_pos sqrt3_pos (by linarith)) (by positivity)
  have := Real.sqrt_pos.mp this
  linarith

private lemma th_deriv {m : ℝ} (hm : m < 1) : HasDerivAt th (√3 / 2 * om9 m) m := by
  have hq := q_pos m
  have hs : 0 < √(1 - 9 * mu m) := Real.sqrt_pos.mpr hq
  have hs2 : √(1 - 9 * mu m) ^ 2 = 1 - 9 * mu m := Real.sq_sqrt hq.le
  have h3 := sqrt3_pos
  have h3' := sqrt3_sq
  have hR : HasDerivAt (fun m : ℝ => 3 * (m ^ 2 - m / 2 - 1 / 6)) (3 * (2 * m - 1 / 2)) m := by
    have := (((hasDerivAt_pow 2 m).sub ((hasDerivAt_id m).div_const 2)).sub_const (1/6)).const_mul 3
    convert this using 1; simp; ring
  have hQ : HasDerivAt (fun m : ℝ => 1 - 9 * mu m) (-9 * (3 * m ^ 2 - 4 * m ^ 3)) m := by
    have := (((hasDerivAt_pow 3 m).mul ((hasDerivAt_id' m).const_sub 1)).const_mul 9).const_sub 1
    unfold mu
    convert this using 1; simp; ring
  have hS := hQ.sqrt hq.ne'
  have hX := hR.div hS hs.ne'
  have hx2 := xx_sq_lt hm
  have h1 : xx m ≠ -1 := by intro h; rw [h] at hx2; norm_num at hx2
  have h2 : xx m ≠ 1 := by intro h; rw [h] at hx2; norm_num at hx2
  have hA := (hasDerivAt_arccos h1 h2).comp m hX
  unfold th
  refine hA.congr_deriv ?_
  rw [sqrt_one_sub_xx hm]
  unfold om9
  rw [hs2]
  have h1m : (1 - m) ≠ 0 := by linarith
  have hq0 := hq.ne'
  generalize √(1 - 9 * mu m) = s at hs hs2 ⊢
  have hs0 := hs.ne'
  have h30 := h3.ne'
  field_simp
  simp only [mu] at hs2
  linear_combination (-36 * (4 * m - 1)) * hs2 - ((1 - m) * 6 * (m * (m * 3 - 6) + 2)) * h3'

private lemma th_mem {m : ℝ} (hm : m < 1) : 0 < th m ∧ th m < π := by
  have h := xx_sq_lt hm
  refine ⟨arccos_pos.mpr ?_, arccos_lt_pi.mpr ?_⟩ <;> nlinarith

private lemma log_sin_th {m : ℝ} (hm : m < 1) :
    log (sin (th m)) = log 3 / 2 + log (1 - m) - log 2 - log (1 - 9 * mu m) / 2 := by
  have hq := q_pos m
  have hs : 0 < √(1 - 9 * mu m) := Real.sqrt_pos.mpr hq
  unfold th
  rw [sin_arccos, sqrt_one_sub_xx hm, log_div (mul_pos sqrt3_pos (by linarith)).ne'
    (by positivity), log_mul sqrt3_pos.ne' (by linarith), log_mul (by norm_num) hs.ne',
    log_sqrt (by norm_num), log_sqrt hq.le]
  ring

private noncomputable def HH (m : ℝ) : ℝ :=
  2 / √3 * (log 3 * th m - 2 * (th m * log 2 + SS (th m)))

private lemma HH_cont : Continuous HH := by
  unfold HH
  have := th_cont
  have := SS_cont.comp th_cont
  fun_prop

private lemma HH_deriv {m : ℝ} (hm : m < 1) :
    HasDerivAt HH (log (1 - 9 * mu m) * om9 m - 2 * (log (1 - m) * om9 m)) m := by
  have hth := th_deriv hm
  obtain ⟨hp, hlt⟩ := th_mem hm
  have hSS := (SS_deriv hp hlt).comp m hth
  have hH := ((hth.const_mul (log 3)).sub (((hth.mul_const (log 2)).add hSS).const_mul 2)).const_mul
    (2 / √3)
  refine hH.congr_deriv ?_
  rw [log_sin_th hm]
  have := sqrt3_pos.ne'
  field_simp
  ring

private lemma HH_one : HH 1 = 0 := by
  simp [HH, th_one, SS]

private lemma HH_zero : HH 0 = -(2 * IM9 - 4 / (3 * √3) * (π * log 3) + Kc) + 2 * IM9 := by
  rw [HH, th_zero, SS_two_pi_div_three]
  have := sqrt3_pos.ne'
  have h3' := sqrt3_sq
  field_simp
  ring

/-- `∫₀¹ om9 = -4π/(3√3)`, from `ϑ(1) - ϑ(0) = -2π/3`. -/
theorem integral_om9 : ∫ m in (0:ℝ)..1, om9 m = -4 * π / (3 * √3) := by
  have hom : Continuous om9 := by
    unfold om9
    exact (by fun_prop : Continuous fun m : ℝ => 3 * m ^ 2 - 6 * m + 2).div
      (by unfold mu; fun_prop) (fun m => (q_pos m).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    th_cont.continuousOn (fun m hm => th_deriv hm.2)
    ((hom.intervalIntegrable 0 1).const_mul (√3 / 2))
  rw [intervalIntegral.integral_const_mul, th_one, th_zero] at h
  have h3 : (0 : ℝ) < √3 := sqrt3_pos
  field_simp
  nlinarith [h, sqrt3_sq]

/-- Piece E1. -/
theorem piece419E1 : IL9 = 2 * IM9 - 4 / (3 * √3) * (π * log 3) + Kc := by
  have hc1 : Continuous fun m => log (1 - 9 * mu m) * om9 m := by
    have hom : Continuous om9 := by
      unfold om9
      have h1 : Continuous (fun m : ℝ => 3 * m ^ 2 - 6 * m + 2) := by fun_prop
      have h2 : Continuous (fun m : ℝ => 1 - 9 * mu m) := by unfold mu; fun_prop
      exact h1.div h2 (fun m => (q_pos m).ne')
    have h2 : Continuous (fun m : ℝ => 1 - 9 * mu m) := by unfold mu; fun_prop
    exact (h2.log (fun m => (q_pos m).ne')).mul hom
  have hom : Continuous om9 := by
    unfold om9
    have h1 : Continuous (fun m : ℝ => 3 * m ^ 2 - 6 * m + 2) := by fun_prop
    have h2 : Continuous (fun m : ℝ => 1 - 9 * mu m) := by unfold mu; fun_prop
    exact h1.div h2 (fun m => (q_pos m).ne')
  have hi1 : IntervalIntegrable (fun m => log (1 - 9 * mu m) * om9 m) volume 0 1 :=
    hc1.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun m => log (1 - m) * om9 m) volume 0 1 := by
    have hl := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1
    simp only [sub_zero, sub_self] at hl
    exact hl.symm.mul_continuousOn hom.continuousOn
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    HH_cont.continuousOn (fun m hm => HH_deriv hm.2) (hi1.sub (hi2.const_mul 2))
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul 2), intervalIntegral.integral_const_mul,
    HH_one, HH_zero] at key
  unfold IL9
  unfold IM9 at key ⊢
  linarith

end Sun423
