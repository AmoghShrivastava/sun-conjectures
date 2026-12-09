import Sun423.Eq419Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Algebra.BigOperators.Fin

namespace Sun423

/-! ## (B-logPhi): copy of the proof of piece E1 (paper (B-ImLam)), kept in its own namespace. -/
namespace E1c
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

/-- Piece E1. -/
theorem e1_main : IL9 = 2 * IM9 - 4 / (3 * √3) * (π * log 3) + Kc := by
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

end E1c

open MeasureTheory Set Real Filter Topology

private noncomputable def rr (m : ℝ) : ℝ := √(m * (1 - m))
private noncomputable def ss (m : ℝ) : ℝ := 3 * m * rr m

private lemma rr_sq {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : rr m ^ 2 = m * (1 - m) :=
  Real.sq_sqrt (mul_nonneg h0 (by linarith))

private lemma rr_pos {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : 0 < rr m :=
  Real.sqrt_pos.mpr (mul_pos h0 (by linarith))

private lemma rr_nonneg (m : ℝ) : 0 ≤ rr m := Real.sqrt_nonneg _

private lemma ss_sq {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : ss m ^ 2 = 9 * mu m := by
  have := rr_sq h0 h1
  simp only [ss, mu]; linear_combination (9 * m ^ 2) * this

private lemma one_sub_nine_mu_pos (m : ℝ) : 13 / 256 ≤ 1 - 9 * mu m := by
  simp only [mu]
  nlinarith [mul_nonneg (sq_nonneg (m - 3 / 4)) (show 0 ≤ (m + 1/4) ^ 2 + 1 / 8 by positivity)]

private lemma ss_nonneg {m : ℝ} (h0 : 0 ≤ m) : 0 ≤ ss m := by
  simp only [ss]; have := rr_nonneg m; positivity

private lemma ss_lt_one {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : ss m < 1 := by
  have h2 := ss_sq h0 h1
  have h3 := one_sub_nine_mu_pos m
  have h4 := ss_nonneg h0
  nlinarith

private lemma ss_pos {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : 0 < ss m := by
  simp only [ss]; have := rr_pos h0 h1; positivity

private lemma sqrt_nine_mu {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : √(9 * mu m) = ss m := by
  rw [← ss_sq h0 h1, Real.sqrt_sq (ss_nonneg h0)]

private lemma sigma_param {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    ∃ σ : ℝ, 0 < σ ∧ m = 1 / (1 + σ ^ 2) ∧ rr m = σ / (1 + σ ^ 2) := by
  have hr := rr_pos h0 h1
  have hr2 := rr_sq h0.le h1.le
  have key : 1 + (rr m / m) ^ 2 = 1 / m := by
    rw [div_pow, hr2]; field_simp; ring
  refine ⟨rr m / m, div_pos hr h0, ?_, ?_⟩
  · rw [key]; field_simp
  · rw [key]; field_simp

/-! The point `V(m) ∈ ℂ` (the paper's `u/(u-1)` in the variable `m`). -/
private noncomputable def VX (m : ℝ) : ℝ := (1 - 3 / 2 * m ^ 2) / (1 + ss m)
private noncomputable def VYb (m : ℝ) : ℝ := m * (1 - 3 / 2 * m) / (1 + ss m)
private noncomputable def VV (m : ℝ) : ℂ := (VX m : ℂ) + ((√3 * VYb m : ℝ) : ℂ) * Complex.I

private lemma sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma normSq_VV {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    Complex.normSq (VV m) = (1 - ss m) / (1 + ss m) := by
  have hs := ss_nonneg h0
  have hs2 := ss_sq h0 h1
  have hp : (1 + ss m) ≠ 0 := by positivity
  rw [VV, Complex.normSq_add_mul_I, mul_pow, sqrt3_sq]
  have h : VX m ^ 2 + 3 * VYb m ^ 2 = (1 - 9 * mu m) / (1 + ss m) ^ 2 := by
    simp only [VX, VYb, mu]; field_simp; ring
  rw [h, show 1 - 9 * mu m = (1 - ss m) * (1 + ss m) by linear_combination hs2]
  field_simp

private lemma one_sub_VV (m : ℝ) :
    1 - VV m = ((1 - VX m : ℝ) : ℂ) + ((-(√3 * VYb m)) : ℝ) * Complex.I := by
  simp only [VV]; push_cast; ring

private lemma normSq_one_sub_VV {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    Complex.normSq (1 - VV m) = 3 * m ^ 2 / (1 + ss m) := by
  have hs := ss_nonneg h0
  have hs2 := ss_sq h0 h1
  have hp : (1 + ss m) ≠ 0 := by positivity
  rw [one_sub_VV, Complex.normSq_add_mul_I, neg_sq, mul_pow, sqrt3_sq]
  simp only [VX, VYb]
  field_simp
  simp only [mu] at hs2
  linear_combination 4 * hs2

/-! Derivatives. -/
private noncomputable def rd (m : ℝ) : ℝ := (1 - 2 * m) / (2 * rr m)
private noncomputable def sd (m : ℝ) : ℝ := 3 * rr m + 3 * m * rd m
private noncomputable def VXd (m : ℝ) : ℝ :=
  (-3 * m * (1 + ss m) - (1 - 3 / 2 * m ^ 2) * sd m) / (1 + ss m) ^ 2
private noncomputable def VYbd (m : ℝ) : ℝ :=
  ((1 - 3 * m) * (1 + ss m) - m * (1 - 3 / 2 * m) * sd m) / (1 + ss m) ^ 2
private noncomputable def VVd (m : ℝ) : ℂ := (VXd m : ℂ) + ((√3 * VYbd m : ℝ) : ℂ) * Complex.I

private lemma rr_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt rr (rd m) m := by
  have hne : m * (1 - m) ≠ 0 := (mul_pos h0 (by linarith)).ne'
  have := ((hasDerivAt_id' m).mul ((hasDerivAt_const m (1 : ℝ)).sub (hasDerivAt_id' m))).sqrt
    (by simpa using hne)
  exact this.congr_deriv (by simp only [rd, rr, Pi.mul_apply, Pi.sub_apply]; ring)

private lemma ss_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt ss (sd m) m := by
  have := ((hasDerivAt_id' m).const_mul 3).mul (rr_hasDerivAt h0 h1)
  exact this.congr_deriv (by simp only [sd]; ring)

private lemma VX_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt VX (VXd m) m := by
  have hp : (1 + ss m) ≠ 0 := by have := ss_nonneg h0.le; positivity
  have := (((hasDerivAt_pow 2 m).const_mul (3 / 2)).const_sub 1).div
    ((ss_hasDerivAt h0 h1).const_add 1) hp
  exact this.congr_deriv (by simp only [VXd]; push_cast; ring)

private lemma VYb_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt VYb (VYbd m) m := by
  have hp : (1 + ss m) ≠ 0 := by have := ss_nonneg h0.le; positivity
  have := ((hasDerivAt_id' m).mul (((hasDerivAt_id' m).const_mul (3 / 2)).const_sub 1)).div
    ((ss_hasDerivAt h0 h1).const_add 1) hp
  exact this.congr_deriv (by simp only [VYbd, Pi.mul_apply]; ring)

private lemma VV_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt VV (VVd m) m := by
  have := (VX_hasDerivAt h0 h1).ofReal_comp.add
    ((((VYb_hasDerivAt h0 h1).const_mul √3).ofReal_comp).mul_const Complex.I)
  exact this

/-! Values in the rational parametrisation `m = 1/(1+σ²)`. -/
private lemma sig_vals {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    ∃ σ : ℝ, 0 < σ ∧ m = 1 / (1 + σ ^ 2) ∧ rr m = σ / (1 + σ ^ 2) ∧
      ss m = 3 * σ / (1 + σ ^ 2) ^ 2 ∧
      1 + ss m = ((1 + σ ^ 2) ^ 2 + 3 * σ) / (1 + σ ^ 2) ^ 2 ∧
      1 - ss m = ((1 + σ ^ 2) ^ 2 - 3 * σ) / (1 + σ ^ 2) ^ 2 ∧
      1 - 9 * mu m = ((1 + σ ^ 2) ^ 2 - 3 * σ) * ((1 + σ ^ 2) ^ 2 + 3 * σ) / (1 + σ ^ 2) ^ 4 ∧
      om9 m = (2 * (1 + σ ^ 2) ^ 2 - 6 * (1 + σ ^ 2) + 3) * (1 + σ ^ 2) ^ 2 /
        (((1 + σ ^ 2) ^ 2 - 3 * σ) * ((1 + σ ^ 2) ^ 2 + 3 * σ)) ∧
      0 < (1 + σ ^ 2) ^ 2 - 3 * σ := by
  obtain ⟨σ, hσ, hm, hr⟩ := sigma_param h0 h1
  have hT : 0 < 1 + σ ^ 2 := by positivity
  have hs : ss m = 3 * σ / (1 + σ ^ 2) ^ 2 := by
    rw [ss, hr, hm]; field_simp
  have hlt := ss_lt_one h0.le h1.le
  have hpos : 0 < (1 + σ ^ 2) ^ 2 - 3 * σ := by
    rw [hs, div_lt_one (by positivity)] at hlt; linarith
  have hmu : 1 - 9 * mu m = ((1 + σ ^ 2) ^ 2 - 3 * σ) * ((1 + σ ^ 2) ^ 2 + 3 * σ) / (1 + σ ^ 2) ^ 4 := by
    simp only [mu, hm]; field_simp; ring
  refine ⟨σ, hσ, hm, hr, hs, ?_, ?_, hmu, ?_, hpos⟩
  · rw [hs]; field_simp
  · rw [hs]; field_simp
  · have hq : 0 < (1 + σ ^ 2) ^ 2 + 3 * σ := by positivity
    rw [om9, hmu, hm]; field_simp; ring

private lemma alg0 {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    (VXd m * VX m + 3 * (VYbd m * VYb m)) / ((1 - ss m) / (1 + ss m))
      = (-sd m / (1 - ss m) - sd m / (1 + ss m)) / 2 := by
  obtain ⟨σ, hσ, hm, hr, hs, hsp, hsm, hmu, hom, hpos⟩ := sig_vals h0 h1
  have hT : 0 < 1 + σ ^ 2 := by positivity
  have hq : 0 < (1 + σ ^ 2) ^ 2 + 3 * σ := by positivity
  simp only [VXd, VYbd, VX, VYb, sd, rd]
  simp only [hsp, hsm]
  simp only [hs, hr]
  subst hm
  field_simp
  ring

private lemma alg1 {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    (VYbd m * VX m - VXd m * VYb m) / ((1 - ss m) / (1 + ss m)) = om9 m / 2 := by
  obtain ⟨σ, hσ, hm, hr, hs, hsp, hsm, hmu, hom, hpos⟩ := sig_vals h0 h1
  have hT : 0 < 1 + σ ^ 2 := by positivity
  have hq : 0 < (1 + σ ^ 2) ^ 2 + 3 * σ := by positivity
  simp only [VXd, VYbd, VX, VYb, sd, rd]
  simp only [hsp, hsm, hom]
  simp only [hs, hr]
  subst hm
  field_simp
  ring

private lemma alg2 {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    (VYbd m * (1 - VX m) + VXd m * VYb m) / (3 * m ^ 2 / (1 + ss m))
      = -1 / (2 * ss m) - (1 - 1 / ss m) * om9 m / 4 := by
  obtain ⟨σ, hσ, hm, hr, hs, hsp, hsm, hmu, hom, hpos⟩ := sig_vals h0 h1
  have hT : 0 < 1 + σ ^ 2 := by positivity
  have hq : 0 < (1 + σ ^ 2) ^ 2 + 3 * σ := by positivity
  simp only [VXd, VYbd, VX, VYb, sd, rd]
  simp only [hsp, hsm, hom]
  simp only [hs, hr]
  subst hm
  field_simp
  ring

/-! The dilogarithm power series (from PieceC). -/
private noncomputable def Li2C (z : ℂ) : ℂ := ∑' n : ℕ, z ^ (n + 1) / ((n : ℂ) + 1) ^ 2

private lemma Li2C_hasDerivAt {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt Li2C (∑' n : ℕ, z ^ n / ((n : ℂ) + 1)) z := by
  set r : ℝ := (‖z‖ + 1) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hzr : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hr]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => r ^ n)
    (g := fun n w => w ^ (n + 1) / ((n : ℂ) + 1) ^ 2) (g' := fun n w => w ^ n / ((n : ℂ) + 1))
    (summable_geometric_of_lt_one hr0 hr1) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    ?_ ?_ (Metric.mem_ball_self (by linarith [norm_nonneg z])) ?_ hzr
  · intro n w _
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have := ((hasDerivAt_pow (n + 1) w).div_const (((n : ℂ) + 1) ^ 2))
    convert this using 1
    push_cast
    field_simp
  · intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_div, norm_pow]
    have h1 : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
      rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    calc ‖w‖ ^ n / ‖(n : ℂ) + 1‖ ≤ ‖w‖ ^ n / 1 := by
          apply div_le_div_of_nonneg_left (by positivity) one_pos h1
      _ ≤ r ^ n := by rw [div_one]; exact pow_le_pow_left₀ (norm_nonneg _) hw.le n
  · simp

private lemma mul_tsum_eq_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    z * ∑' n : ℕ, z ^ n / ((n : ℂ) + 1) = -Complex.log (1 - z) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero, Nat.cast_add, Nat.cast_one] at h
  have h2 : HasSum (fun n : ℕ => z * (z ^ n / ((n : ℂ) + 1))) (-Complex.log (1 - z)) := by
    convert h using 2 with n
    ring
  rw [← h2.tsum_eq, tsum_mul_left]

private lemma Li2C_continuousOn : ContinuousOn Li2C (Metric.closedBall 0 1) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (fun n => ?_) hs ?_
  · exact ((continuous_pow (n + 1)).div_const _).continuousOn
  · intro n z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_div, norm_pow, norm_pow]
    have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [h1]
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hz

/-! The function `F(m) = D(V(m))` (Bloch–Wigner function along the path). -/
private noncomputable def ell (m : ℝ) : ℝ := (Real.log (1 - ss m) - Real.log (1 + ss m)) / 2
private noncomputable def elld (m : ℝ) : ℝ := (-sd m / (1 - ss m) - sd m / (1 + ss m)) / 2
private noncomputable def Fd (m : ℝ) : ℝ :=
  (Li2C (VV m)).im + (Complex.log (1 - VV m)).im * ell m
private noncomputable def lam1 (m : ℝ) : ℝ := Real.log 3 / 2 + Real.log m - Real.log (1 + ss m) / 2
private noncomputable def gam (m : ℝ) : ℝ := √3 * (-1 / (2 * ss m) - (1 - 1 / ss m) * om9 m / 4)

private lemma ell_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt ell (elld m) m := by
  have hs := ss_pos h0 h1
  have hl := ss_lt_one h0.le h1.le
  have := ((((ss_hasDerivAt h0 h1).const_sub 1).log (by linarith)).sub
    (((ss_hasDerivAt h0 h1).const_add 1).log (by linarith))).div_const 2
  exact this.congr_deriv (by simp only [elld])

private lemma sqrt3_mul : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)

private lemma VV_norm_lt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : ‖VV m‖ < 1 := by
  have hs := ss_pos h0 h1
  have h : ‖VV m‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, normSq_VV h0.le h1.le, div_lt_one (by linarith)]; linarith
  nlinarith [norm_nonneg (VV m)]

private lemma VV_norm_le {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : ‖VV m‖ ≤ 1 := by
  have hs := ss_nonneg h0
  have h : ‖VV m‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, normSq_VV h0 h1, div_le_one (by linarith)]; linarith
  nlinarith [norm_nonneg (VV m)]

private lemma VV_ne_zero {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : VV m ≠ 0 := by
  have hs := ss_nonneg h0
  have hl := ss_lt_one h0 h1
  intro h
  have := normSq_VV h0 h1
  rw [h, map_zero] at this
  have : 0 < (1 - ss m) / (1 + ss m) := div_pos (by linarith) (by linarith)
  linarith

private lemma one_sub_VX_pos {m : ℝ} (h0 : 0 < m) : 0 < 1 - VX m := by
  have hs := ss_nonneg h0.le
  rw [VX, one_sub_div (by positivity)]
  apply div_pos _ (by positivity)
  have : 0 < m ^ 2 := by positivity
  nlinarith

private lemma one_sub_VV_slit {m : ℝ} (h0 : 0 < m) : 1 - VV m ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, one_sub_VV]
  left; simpa using one_sub_VX_pos h0

private lemma w_re {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : (VVd m / VV m).re = elld m := by
  rw [Complex.div_re, normSq_VV h0.le h1.le, elld, ← alg0 h0 h1]
  simp only [VVd, VV, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [← add_div]
  congr 1
  linear_combination (VYbd m * VYb m) * sqrt3_mul

private lemma w_im {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : (VVd m / VV m).im = √3 / 2 * om9 m := by
  rw [Complex.div_im, normSq_VV h0.le h1.le]
  simp only [VVd, VV, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  calc _ = √3 * ((VYbd m * VX m - VXd m * VYb m) / ((1 - ss m) / (1 + ss m))) := by ring
    _ = _ := by rw [alg1 h0 h1]; ring

private lemma g_im {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : (VVd m / (1 - VV m)).im = gam m := by
  rw [Complex.div_im, normSq_one_sub_VV h0.le h1.le, one_sub_VV]
  simp only [VVd, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  calc _ = √3 * ((VYbd m * (1 - VX m) + VXd m * VYb m) / (3 * m ^ 2 / (1 + ss m))) := by ring
    _ = _ := by rw [alg2 h0 h1]; rfl

private lemma L_re {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    (Complex.log (1 - VV m)).re = lam1 m := by
  have hs := ss_nonneg h0.le
  rw [Complex.log_re]
  have : Real.log ‖1 - VV m‖ = Real.log (‖1 - VV m‖ ^ 2) / 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [this, Complex.sq_norm, normSq_one_sub_VV h0.le h1.le, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, lam1]
  push_cast; ring

private lemma Fd_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    HasDerivAt Fd (-(lam1 m) * (√3 / 2 * om9 m) - gam m * ell m) m := by
  have hV := VV_hasDerivAt h0 h1
  have hn := VV_norm_lt h0 h1
  have hL := (Li2C_hasDerivAt hn).comp m hV
  have hI := Complex.imCLM.hasFDerivAt.comp_hasDerivAt m hL
  have hlog := ((hasDerivAt_const m (1 : ℂ)).sub hV).clog_real (one_sub_VV_slit h0)
  have hlogI := Complex.imCLM.hasFDerivAt.comp_hasDerivAt m hlog
  have := hI.add (hlogI.mul (ell_hasDerivAt h0 h1))
  refine this.congr_deriv ?_
  have hS := mul_tsum_eq_neg_log hn
  have hV0 := VV_ne_zero h0.le h1.le
  have e1 : (∑' n : ℕ, VV m ^ n / ((n : ℂ) + 1)) * VVd m
      = -Complex.log (1 - VV m) * (VVd m / VV m) := by
    rw [← hS]; field_simp
  have e2 : (0 - VVd m) / (1 - VV m) = -(VVd m / (1 - VV m)) := by ring
  simp only [Function.comp_apply, Pi.sub_apply, Complex.imCLM_apply, e1, e2, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, w_re h0 h1, w_im h0 h1, g_im h0 h1, L_re h0 h1]
  ring

/-! The value `Im Li₂(ω̄) = -(√3/2) K`. -/
private noncomputable def zeta3 : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((-(√3 / 2)) : ℝ) * Complex.I

private lemma zeta3_sq : zeta3 ^ 2 = ((-1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h := sqrt3_mul
  apply Complex.ext <;> simp [zeta3, pow_two] <;> nlinarith [h]

private lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  have h := sqrt3_mul
  rw [pow_succ, zeta3_sq]
  apply Complex.ext <;> simp [zeta3] <;> nlinarith [h]

private lemma zeta3_norm : ‖zeta3‖ = 1 := by
  have h : ‖zeta3‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, zeta3, Complex.normSq_add_mul_I, neg_sq]; simp only [div_pow, sqrt3_sq]; norm_num
  nlinarith [norm_nonneg zeta3]

private lemma summable_inv_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

private lemma Li2C_zeta3 : (Li2C zeta3).im = -(√3 / 2) * Kc := by
  have hsC : Summable (fun n : ℕ => zeta3 ^ (n + 1) / ((n : ℂ) + 1) ^ 2) := by
    refine Summable.of_norm_bounded summable_inv_sq (fun n => ?_)
    rw [norm_div, norm_pow, norm_pow, zeta3_norm, one_pow]
    have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [h1]
  rw [Li2C, Complex.im_tsum hsC]
  have hterm : ∀ n : ℕ, (zeta3 ^ (n + 1) / ((n : ℂ) + 1) ^ 2).im
      = (zeta3 ^ (n + 1)).im / ((n : ℝ) + 1) ^ 2 := by
    intro n
    rw [show ((n : ℂ) + 1) ^ 2 = ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im]
  simp_rw [hterm]
  have hsR : Summable (fun n : ℕ => (zeta3 ^ (n + 1)).im / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.of_norm_bounded summable_inv_sq (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
    gcongr
    calc |(zeta3 ^ (n + 1)).im| ≤ ‖zeta3 ^ (n + 1)‖ := Complex.abs_im_le_norm _
      _ = 1 := by rw [norm_pow, zeta3_norm, one_pow]
  rw [Nat.sumByResidueClasses hsR 3]
  show (∑ j : Fin 3, ∑' k, (zeta3 ^ ((j : ℕ) + 3 * k + 1)).im
      / ((((j : ℕ) + 3 * k : ℕ) : ℝ) + 1) ^ 2) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  have e0 : ∀ k : ℕ, (zeta3 ^ (((0 : Fin 3) : ℕ) + 3 * k + 1)).im
      / (((((0 : Fin 3) : ℕ) + 3 * k : ℕ) : ℝ) + 1) ^ 2
      = -(√3 / 2) * (1 / (3 * (k : ℝ) + 1) ^ 2) := by
    intro k
    rw [show ((0 : Fin 3) : ℕ) + 3 * k + 1 = 3 * k + 1 by simp, pow_succ, pow_mul, zeta3_cube,
      one_pow, one_mul]
    simp [zeta3]; ring
  have e1 : ∀ k : ℕ, (zeta3 ^ (((Fin.succ 0 : Fin 3) : ℕ) + 3 * k + 1)).im
      / (((((Fin.succ 0 : Fin 3) : ℕ) + 3 * k : ℕ) : ℝ) + 1) ^ 2
      = (√3 / 2) * (1 / (3 * (k : ℝ) + 2) ^ 2) := by
    intro k
    rw [show ((Fin.succ 0 : Fin 3) : ℕ) + 3 * k + 1 = 3 * k + 2 by simp; ring, pow_add, pow_mul,
      zeta3_cube, one_pow, one_mul, zeta3_sq]
    simp; ring
  have e2 : ∀ k : ℕ, (zeta3 ^ (((Fin.succ (Fin.succ 0) : Fin 3) : ℕ) + 3 * k + 1)).im
      / (((((Fin.succ (Fin.succ 0) : Fin 3) : ℕ) + 3 * k : ℕ) : ℝ) + 1) ^ 2 = 0 := by
    intro k
    rw [show ((Fin.succ (Fin.succ 0) : Fin 3) : ℕ) + 3 * k + 1 = 3 * (k + 1) by simp; ring,
      pow_mul, zeta3_cube, one_pow]
    simp
  have hA : Summable (fun k : ℕ => 1 / (3 * (k : ℝ) + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_inv_sq
    apply one_div_le_one_div_of_le (by positivity); nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hB : Summable (fun k : ℕ => 1 / (3 * (k : ℝ) + 2) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_inv_sq
    apply one_div_le_one_div_of_le (by positivity); nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  simp only [Fin.succ_zero_eq_one] at e1 e2 ⊢
  simp_rw [e0, e1, e2]
  rw [tsum_zero, tsum_mul_left, tsum_mul_left, Kc, hA.tsum_sub hB]
  ring

/-! The auxiliary function `W(m) = 2 m (1-m) A(9μ)`, whose derivative links `∫ A` with `IJ9`. -/
private noncomputable def WW (m : ℝ) : ℝ :=
  rr m / (3 * m) * (Real.log (1 + ss m) - Real.log (1 - ss m))
private noncomputable def AA (m : ℝ) : ℝ := (Real.log (1 + ss m) - Real.log (1 - ss m)) / (2 * ss m)

private lemma alg3 {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    (rd m * (3 * m) - rr m * 3) / (3 * m) ^ 2 = -1 / (2 * ss m) := by
  obtain ⟨σ, hσ, hm, hr, hs, hsp, hsm, hmu, hom, hpos⟩ := sig_vals h0 h1
  have hT : 0 < 1 + σ ^ 2 := by positivity
  simp only [rd]
  simp only [hs, hr]
  subst hm
  field_simp
  ring

private lemma alg4 {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    rr m / (3 * m) * (sd m / (1 + ss m) - -sd m / (1 - ss m)) = (3 - 4 * m) / (1 - 9 * mu m) := by
  obtain ⟨σ, hσ, hm, hr, hs, hsp, hsm, hmu, hom, hpos⟩ := sig_vals h0 h1
  have hT : 0 < 1 + σ ^ 2 := by positivity
  have hq : 0 < (1 + σ ^ 2) ^ 2 + 3 * σ := by positivity
  have hq' := hq.ne'
  have hpos' := hpos.ne'
  have hD : 1 - σ * 3 + σ ^ 2 * 2 + σ ^ 4 ≠ 0 := by
    intro h; apply hpos'; linear_combination h
  simp only [sd, rd]
  simp only [hsp, hsm, hmu]
  simp only [hr]
  subst hm
  field_simp
  ring_nf
  field_simp
  ring

private lemma WW_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    HasDerivAt WW ((3 - 4 * m) / (1 - 9 * mu m) - AA m) m := by
  have hs := ss_pos h0 h1
  have hl := ss_lt_one h0.le h1.le
  have hq := ((rr_hasDerivAt h0 h1).div ((hasDerivAt_id' m).const_mul 3)
    (by positivity : (3 * m) ≠ 0))
  have hlg := (((ss_hasDerivAt h0 h1).const_add 1).log (by linarith)).sub
    (((ss_hasDerivAt h0 h1).const_sub 1).log (by linarith))
  have := hq.mul hlg
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.div_apply, mul_one]
  rw [alg3 h0 h1, alg4 h0 h1, AA]
  field_simp
  ring

private noncomputable def fA (m : ℝ) : ℝ :=
  log ((1 + √(9 * mu m)) / (1 - √(9 * mu m))) / (2 * √(9 * mu m)) * om9 m

private noncomputable def GG (m : ℝ) : ℝ :=
  √3 / 2 * (fA m + log (1 - 9 * mu m) * om9 m / 2 - Real.log 3 * om9 m - 2 * (log m * om9 m))
    - √3 * ((3 - 4 * m) / (1 - 9 * mu m))

private noncomputable def HH (m : ℝ) : ℝ := 2 * Fd m - √3 * WW m

private lemma HH_hasDerivAt {m : ℝ} (h0 : 0 < m) (h1 : m < 1) : HasDerivAt HH (GG m) m := by
  have hs := ss_pos h0 h1
  have hl := ss_lt_one h0.le h1.le
  have := ((Fd_hasDerivAt h0 h1).const_mul 2).sub ((WW_hasDerivAt h0 h1).const_mul √3)
  refine this.congr_deriv ?_
  have e1 : log ((1 + √(9 * mu m)) / (1 - √(9 * mu m)))
      = Real.log (1 + ss m) - Real.log (1 - ss m) := by
    rw [sqrt_nine_mu h0.le h1.le, Real.log_div (by linarith) (by linarith)]
  have e2 : log (1 - 9 * mu m) = Real.log (1 - ss m) + Real.log (1 + ss m) := by
    rw [← ss_sq h0.le h1.le, show 1 - ss m ^ 2 = (1 - ss m) * (1 + ss m) by ring,
      Real.log_mul (by linarith) (by linarith)]
  rw [GG, fA, e1, e2, sqrt_nine_mu h0.le h1.le]
  simp only [lam1, gam, ell, AA]
  field_simp
  ring

/-! Continuity. -/
private lemma rr_cont : Continuous rr := by unfold rr; fun_prop
private lemma ss_cont : Continuous ss := by
  have := rr_cont
  unfold ss; fun_prop

private lemma VV_contAt {m : ℝ} (h0 : 0 ≤ m) : ContinuousAt VV m := by
  have hp : 1 + ss m ≠ 0 := (by have := ss_nonneg h0; linarith : (0 : ℝ) < 1 + ss m).ne'
  have hd : ContinuousAt (fun x => 1 + ss x) m := (continuous_const.add ss_cont).continuousAt
  have hX : ContinuousAt VX m :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt).div hd hp
  have hY : ContinuousAt VYb m :=
    ((continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt).div
      hd hp
  show ContinuousAt (fun m => (VX m : ℂ) + ((√3 * VYb m : ℝ) : ℂ) * Complex.I) m
  fun_prop

private lemma ell_contAt {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : ContinuousAt ell m := by
  have hs := ss_nonneg h0
  have hl := ss_lt_one h0 h1
  have c1 : ContinuousAt (fun x => 1 - ss x) m := (continuous_const.sub ss_cont).continuousAt
  have c2 : ContinuousAt (fun x => 1 + ss x) m := (continuous_const.add ss_cont).continuousAt
  exact ((c1.log (by linarith)).sub (c2.log (by linarith))).div_const 2

private lemma ell_zero : ell 0 = 0 := by simp [ell, ss]
private lemma ell_one : ell 1 = 0 := by simp [ell, ss, rr]

private lemma Fd_contOn : ContinuousOn Fd (Icc 0 1) := by
  have hVc : ContinuousOn VV (Icc 0 1) := fun m hm => (VV_contAt hm.1).continuousWithinAt
  have h1 : ContinuousOn (fun m => (Li2C (VV m)).im) (Icc 0 1) := by
    have := Li2C_continuousOn.comp hVc (fun m hm => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact VV_norm_le hm.1 hm.2)
    exact Complex.continuous_im.comp_continuousOn this
  have h2 : ContinuousOn (fun m => (Complex.log (1 - VV m)).im * ell m) (Icc 0 1) := by
    intro m hm
    rcases eq_or_lt_of_le hm.1 with h | h
    · subst h
      show Tendsto _ _ _
      simp only [ell_zero, mul_zero]
      refine squeeze_zero_norm' (a := fun m => π * |ell m|) ?_ ?_
      · filter_upwards with x
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Complex.log_im]
        exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
      · have := ((continuous_abs.continuousAt.comp (ell_contAt le_rfl zero_le_one)).const_mul π)
        have h' := this.tendsto
        simp only [Function.comp_def, ell_zero, abs_zero, mul_zero] at h'
        exact h'.mono_left nhdsWithin_le_nhds
    · have c1 : ContinuousAt (fun x => Complex.log (1 - VV x)) m :=
        (continuousAt_const.sub (VV_contAt hm.1)).clog (one_sub_VV_slit h)
      exact ((Complex.continuous_im.continuousAt.comp c1).mul
        (ell_contAt hm.1 hm.2)).continuousWithinAt
  exact h1.add h2

private lemma logdiff_bound {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    0 ≤ Real.log (1 + s) - Real.log (1 - s) ∧ Real.log (1 + s) - Real.log (1 - s) ≤ 2 * s / (1 - s) := by
  have hp : 0 < 1 - s := by linarith
  rw [← Real.log_div (by linarith) hp.ne']
  constructor
  · exact Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  · refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hp)).trans (le_of_eq ?_)
    field_simp; ring

private lemma one_sub_ss_ge {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : 13 / 512 ≤ 1 - ss m := by
  have hs := ss_nonneg h0
  have hl := ss_lt_one h0 h1
  have h2 := ss_sq h0 h1
  have h3 := one_sub_nine_mu_pos m
  nlinarith

private lemma WW_bound {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : |WW m| ≤ 1024 / 13 * m := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [WW]
  have hs := ss_nonneg h0
  have hl := ss_lt_one h0 h1
  have hg := one_sub_ss_ge h0 h1
  obtain ⟨hD0, hD1⟩ := logdiff_bound hs hl
  have hr := rr_nonneg m
  have hr2 := rr_sq h0 h1
  have hW0 : 0 ≤ WW m := by unfold WW; positivity
  rw [abs_of_nonneg hW0]
  calc WW m ≤ rr m / (3 * m) * (2 * ss m / (1 - ss m)) := by
        unfold WW; gcongr
    _ = 2 * (m * (1 - m)) / (1 - ss m) := by
        rw [← hr2, ss]; field_simp
    _ ≤ 2 * m / (13 / 512) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
    _ = 1024 / 13 * m := by ring

private lemma WW_contOn : ContinuousOn WW (Icc 0 1) := by
  intro m hm
  rcases eq_or_lt_of_le hm.1 with h | h
  · subst h
    show Tendsto _ _ _
    rw [show WW 0 = 0 by simp [WW]]
    refine squeeze_zero_norm' (a := fun m => 1024 / 13 * m) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.norm_eq_abs]; exact WW_bound hx.1 hx.2
    · have : Tendsto (fun m : ℝ => 1024 / 13 * m) (𝓝 0) (𝓝 (1024 / 13 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  · have hs := ss_nonneg hm.1
    have hl := ss_lt_one hm.1 hm.2
    have c0 : ContinuousAt (fun x => rr x / (3 * x)) m :=
      rr_cont.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by positivity)
    have c1 : ContinuousAt (fun x => 1 - ss x) m := (continuous_const.sub ss_cont).continuousAt
    have c2 : ContinuousAt (fun x => 1 + ss x) m := (continuous_const.add ss_cont).continuousAt
    exact (c0.mul ((c2.log (by linarith)).sub (c1.log (by linarith)))).continuousWithinAt

private lemma HH_contOn : ContinuousOn HH (Icc 0 1) :=
  (continuousOn_const.mul Fd_contOn).sub (continuousOn_const.mul WW_contOn)

/-! Integrability. -/
private lemma om9_cont : Continuous om9 := by
  have hd : Continuous fun m : ℝ => 1 - 9 * mu m := by unfold mu; fun_prop
  show Continuous fun m : ℝ => (3 * m ^ 2 - 6 * m + 2) / (1 - 9 * mu m)
  exact (by fun_prop : Continuous fun m : ℝ => 3 * m ^ 2 - 6 * m + 2).div hd
    (fun m => (by linarith [one_sub_nine_mu_pos m] : (0 : ℝ) < 1 - 9 * mu m).ne')

private lemma om9_bound {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : |om9 m| ≤ 512 / 13 := by
  have hd := one_sub_nine_mu_pos m
  rw [om9, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - 9 * mu m), div_le_iff₀ (by linarith)]
  have : |3 * m ^ 2 - 6 * m + 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith [abs_nonneg (3 * m ^ 2 - 6 * m + 2)]

private lemma fA_bound {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : |fA m| ≤ 512 / 13 * (512 / 13) := by
  rw [fA, sqrt_nine_mu h0 h1, abs_mul]
  have ho := om9_bound h0 h1
  have hs := ss_nonneg h0
  have hl := ss_lt_one h0 h1
  have hg := one_sub_ss_ge h0 h1
  have hA : |Real.log ((1 + ss m) / (1 - ss m)) / (2 * ss m)| ≤ 512 / 13 := by
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h]; norm_num
    obtain ⟨hD0, hD1⟩ := logdiff_bound hs hl
    rw [Real.log_div (by linarith) (by linarith)]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * ss m / (1 - ss m) := hD1
      _ ≤ 2 * ss m / (13 / 512) := by gcongr
      _ = _ := by ring
  exact mul_le_mul hA ho (abs_nonneg _) (by norm_num)

private lemma fA_ii : IntervalIntegrable fA volume 0 1 := by
  have hmeas : Measurable fA := by
    have hmu : Measurable mu := by unfold mu; fun_prop
    have ho : Measurable om9 := om9_cont.measurable
    unfold fA; fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun m hm => by
      rw [Real.norm_eq_abs]; exact fA_bound hm.1.le hm.2)

private lemma ii2 : IntervalIntegrable (fun m => log (1 - 9 * mu m) * om9 m) volume 0 1 := by
  have hd : Continuous fun m : ℝ => 1 - 9 * mu m := by unfold mu; fun_prop
  exact ((hd.log fun m => (by linarith [one_sub_nine_mu_pos m] : (0 : ℝ) < 1 - 9 * mu m).ne').mul
    om9_cont).intervalIntegrable 0 1

private lemma ii4 : IntervalIntegrable (fun m => log m * om9 m) volume 0 1 :=
  (intervalIntegrable_cont_mul_log om9_cont).congr (fun m _ => mul_comm _ _)

private lemma ii5 : IntervalIntegrable (fun m => (3 - 4 * m) / (1 - 9 * mu m)) volume 0 1 := by
  have hd : Continuous fun m : ℝ => 1 - 9 * mu m := by unfold mu; fun_prop
  exact ((by fun_prop : Continuous fun m : ℝ => 3 - 4 * m).div hd
    fun m => (by linarith [one_sub_nine_mu_pos m] : (0 : ℝ) < 1 - 9 * mu m).ne').intervalIntegrable 0 1

private lemma GG_integral : ∫ m in (0 : ℝ)..1, GG m
    = √3 / 2 * (IA9 + IL9 / 2 - Real.log 3 * (∫ m in (0 : ℝ)..1, om9 m) - 2 * IX0) - √3 * IJ9 := by
  have i3 : IntervalIntegrable om9 volume 0 1 := om9_cont.intervalIntegrable 0 1
  have j1 := fA_ii.add (ii2.div_const 2)
  have j2 := j1.sub (i3.const_mul (Real.log 3))
  have j3 := j2.sub (ii4.const_mul 2)
  unfold GG
  rw [intervalIntegral.integral_sub (j3.const_mul _) (ii5.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub j2 (ii4.const_mul 2), intervalIntegral.integral_sub j1 (i3.const_mul _),
    intervalIntegral.integral_add fA_ii (ii2.div_const 2), intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-! Boundary values. -/
private lemma Li2C_one_im : (Li2C 1).im = 0 := by
  have : Li2C 1 = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, Li2C]
    congr 1; funext n; push_cast; simp
  rw [this, Complex.ofReal_im]

private lemma HH_zero : HH 0 = 0 := by
  have hV : VV 0 = 1 := by
    apply Complex.ext <;> simp [VV, VX, VYb, ss]
  simp [HH, Fd, WW, hV, Li2C_one_im, ell_zero]

private lemma HH_one : HH 1 = -√3 * Kc := by
  have hV : VV 1 = zeta3 := by
    apply Complex.ext <;> simp [VV, VX, VYb, ss, rr, zeta3] <;> ring
  have hW : WW 1 = 0 := by simp [WW, rr]
  simp only [HH, Fd, hV, hW, ell_one, Li2C_zeta3]
  ring

/-- Core identity (the paper's (B-ImY) before inserting (B-logPhi)). -/
private lemma core :
    √3 / 2 * (IA9 + IL9 / 2 - Real.log 3 * (∫ m in (0 : ℝ)..1, om9 m) - 2 * IX0) - √3 * IJ9
      = -√3 * Kc := by
  rw [← GG_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one HH_contOn
    (fun m hm => HH_hasDerivAt hm.1 hm.2) ?_, HH_one, HH_zero, sub_zero]
  have i3 : IntervalIntegrable om9 volume 0 1 := om9_cont.intervalIntegrable 0 1
  exact ((((fA_ii.add (ii2.div_const 2)).sub (i3.const_mul (Real.log 3))).sub
    (ii4.const_mul 2)).const_mul _).sub (ii5.const_mul _)

/-- `∫₀¹ om9 = -4π/(3√3)` (i.e. `⟨1⟩ = ϑ(1) - ϑ(0) = -2π/3`). -/
private lemma int_om9 : ∫ m in (0 : ℝ)..1, om9 m = -(4 * π / (3 * √3)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    E1c.th_cont.continuousOn (fun m hm => E1c.th_deriv hm.2)
    ((om9_cont.intervalIntegrable 0 1).const_mul (√3 / 2))
  rw [intervalIntegral.integral_const_mul, E1c.th_one, E1c.th_zero] at h
  have h3 : (0 : ℝ) < √3 := by positivity
  field_simp
  have := sqrt3_mul
  nlinarith [h, this]

/-- Piece E2. -/
theorem piece419E2 :
    IA9 = 2 * IX0 - IM9 - 2 / (3 * √3) * (π * log 3) - 5 / 2 * Kc + 2 * IJ9 := by
  have hc := core
  have he1 := E1c.e1_main
  rw [int_om9] at hc
  have h3 : (0 : ℝ) < √3 := by positivity
  have := sqrt3_mul
  rw [he1] at hc
  field_simp at hc ⊢
  linear_combination hc

end Sun423
