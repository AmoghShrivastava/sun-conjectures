module

public import Mathlib.Analysis.PSeries
public import Sun423.Eq419Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

namespace Sun423
open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

private noncomputable def lsin (t : ℝ) : ℝ := log 2 + log (sin t)
private noncomputable def Fc (θ : ℝ) : ℝ := ∫ t in (0:ℝ)..θ, lsin t

private lemma lsin_ii (a b : ℝ) : IntervalIntegrable lsin volume a b :=
  intervalIntegrable_const.add (intervalIntegrable_log_sin (a := a) (b := b))

private lemma Fc_cont : Continuous Fc :=
  intervalIntegral.continuous_primitive (fun a b => lsin_ii a b) 0

private lemma Fc_zero : Fc 0 = 0 := by simp [Fc]

private lemma lsin_meas : Measurable lsin := by
  unfold lsin; fun_prop

private lemma Fc_hasDerivAt {θ : ℝ} (h : sin θ ≠ 0) : HasDerivAt Fc (lsin θ) θ := by
  apply intervalIntegral.integral_hasDerivAt_right (lsin_ii 0 θ)
  · exact lsin_meas.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact continuousAt_const.add ((Real.continuousAt_log h).comp continuous_sin.continuousAt)

private noncomputable def Dp (z : ℂ) : ℝ :=
  Fc (Complex.arg z - Complex.arg (1 - z)) - Fc (Complex.arg z) - Fc (-Complex.arg (1 - z))

private noncomputable def DD (z : ℂ) : ℝ :=
  if 0 < z.im then Dp z else if z.im < 0 then -Dp (conj z) else 0

private noncomputable def Lg (w : ℂ) : ℝ := log ‖w‖
private noncomputable def dD (w w' : ℂ) : ℝ := -(Lg (1 - w)) * (w' / w).im - Lg w * (w' / (1 - w)).im

private lemma hasDerivAt_arg_comp {z : ℝ → ℂ} {z' : ℂ} {s : ℝ} (h : HasDerivAt z z' s)
    (hs : z s ∈ Complex.slitPlane) :
    HasDerivAt (fun t => Complex.arg (z t)) (z' / z s).im s := by
  have h1 := h.clog_real hs
  have h2 := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt s h1
  have e : (fun t => Complex.arg (z t)) = (⇑Complex.imCLM ∘ fun t => Complex.log (z t)) := by
    ext t; simp [Complex.log_im]
  rw [e]; simpa using h2

/-- angle facts in the upper half-plane -/
private lemma angles {z : ℂ} (hz : 0 < z.im) :
    0 < Complex.arg z ∧ Complex.arg z < π ∧ -π < Complex.arg (1 - z) ∧ Complex.arg (1 - z) < 0 ∧
    Complex.arg z - Complex.arg (1 - z) < π ∧
    sin (Complex.arg z) = z.im / ‖z‖ ∧ sin (-Complex.arg (1 - z)) = z.im / ‖1 - z‖ ∧
    sin (Complex.arg z - Complex.arg (1 - z)) = z.im / (‖z‖ * ‖1 - z‖) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1z : (1 - z).im < 0 := by simp; linarith
  have hz1 : 1 - z ≠ 0 := fun h => by simp [h] at h1z
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have n1 : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1
  have s1 := Complex.sin_arg z
  have c1 := Complex.cos_arg hz0
  have s2 := Complex.sin_arg (1 - z)
  have c2 := Complex.cos_arg hz1
  have hsum : sin (Complex.arg z - Complex.arg (1 - z)) = z.im / (‖z‖ * ‖1 - z‖) := by
    rw [Real.sin_sub, s1, c1, s2, c2]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    field_simp
    ring
  have a1 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hz.le
  have a1' : Complex.arg z ≠ 0 := by
    intro h; rw [h, Real.sin_zero] at s1
    have : 0 < z.im / ‖z‖ := div_pos hz nz
    linarith
  have a2 : Complex.arg z < π := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have b1 : Complex.arg (1 - z) < 0 := Complex.arg_neg_iff.mpr h1z
  have b2 := Complex.neg_pi_lt_arg (1 - z)
  have hpos : 0 < z.im / (‖z‖ * ‖1 - z‖) := div_pos hz (mul_pos nz n1)
  refine ⟨lt_of_le_of_ne a1 (Ne.symm a1'), a2, b2, b1, ?_, s1, ?_, hsum⟩
  · by_contra hc
    push Not at hc
    have : 0 ≤ sin (Complex.arg z - Complex.arg (1 - z) - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  · rw [Real.sin_neg, s2]; simp; field_simp

private lemma hasDerivAt_Dp {z : ℝ → ℂ} {z' : ℂ} {s : ℝ} (h : HasDerivAt z z' s)
    (hv : 0 < (z s).im) : HasDerivAt (fun t => Dp (z t)) (dD (z s) z') s := by
  obtain ⟨a1, a2, b2, b1, ab, sa, sb, sab⟩ := angles hv
  have hz0 : z s ≠ 0 := fun h => by simp [h] at hv
  have h1z : (1 - z s).im < 0 := by simp; linarith
  have hz1 : 1 - z s ≠ 0 := fun h => by simp [h] at h1z
  have nz : 0 < ‖z s‖ := norm_pos_iff.mpr hz0
  have n1 : 0 < ‖1 - z s‖ := norm_pos_iff.mpr hz1
  have hα := hasDerivAt_arg_comp h (Or.inr hv.ne')
  have h1 : HasDerivAt (fun t => 1 - z t) (0 - z') s := (hasDerivAt_const s (1:ℂ)).sub h
  have hβ := hasDerivAt_arg_comp h1 (Or.inr h1z.ne)
  have spos : 0 < sin (Complex.arg (z s) - Complex.arg (1 - z s)) := by
    rw [sab]; exact div_pos hv (mul_pos nz n1)
  have sapos : 0 < sin (Complex.arg (z s)) := by rw [sa]; exact div_pos hv nz
  have sbpos : 0 < sin (-Complex.arg (1 - z s)) := by rw [sb]; exact div_pos hv n1
  have e1 := (Fc_hasDerivAt spos.ne').comp s (hα.sub hβ)
  have e2 := (Fc_hasDerivAt sapos.ne').comp s hα
  have e3 := (Fc_hasDerivAt sbpos.ne').comp s hβ.neg
  have e := (e1.sub e2).sub e3
  convert e using 1
  · ext t; simp only [Dp, Function.comp, Pi.sub_apply, Pi.neg_apply]
  simp only [dD, Lg, lsin, sab, sa, sb]
  rw [Real.log_div hv.ne' (mul_pos nz n1).ne', Real.log_div hv.ne' nz.ne', Real.log_div hv.ne' n1.ne',
    Real.log_mul nz.ne' n1.ne']
  have : ((0 - z') / (1 - z s)).im = -(z' / (1 - z s)).im := by
    rw [zero_sub, neg_div, Complex.neg_im]
  rw [this]
  ring

private lemma arg_conj' {z : ℂ} (h : z.im ≠ 0) : Complex.arg (conj z) = -Complex.arg z := by
  have hp : Complex.arg z ≠ π := fun hp => h (Complex.arg_eq_pi_iff.mp hp).2
  rw [Complex.arg_conj]; simp [hp]

private lemma dD_conj (w w' : ℂ) : dD (conj w) (conj w') = -dD w w' := by
  simp only [dD, Lg]
  have e1 : 1 - conj w = conj (1 - w) := by simp
  rw [e1, Complex.norm_conj, Complex.norm_conj,
    show conj w' / conj w = conj (w' / w) from (map_div₀ _ _ _).symm,
    show conj w' / conj (1 - w) = conj (w' / (1 - w)) from (map_div₀ _ _ _).symm,
    Complex.conj_im, Complex.conj_im]
  ring

private lemma hasDerivAt_DD {z : ℝ → ℂ} {z' : ℂ} {s : ℝ} (h : HasDerivAt z z' s)
    (hv : (z s).im ≠ 0) : HasDerivAt (fun t => DD (z t)) (dD (z s) z') s := by
  have hc : ContinuousAt (fun t => (z t).im) s :=
    (Complex.continuous_im.continuousAt).comp h.continuousAt
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have hc' : HasDerivAt (fun t => conj (z t)) (conj z') s := by
      simpa [Complex.star_def] using h.star
    have hd := hasDerivAt_Dp hc' (by simpa using neg_pos.mpr hneg)
    have hev : (fun t => -Dp (conj (z t))) =ᶠ[𝓝 s] (fun t => DD (z t)) := by
      filter_upwards [hc.eventually (Iio_mem_nhds hneg)] with t ht
      simp [DD, ht, not_lt.mpr ht.le]
    refine (hd.neg.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [dD_conj]; ring
  · have hd := hasDerivAt_Dp h hpos
    have hev : (fun t => Dp (z t)) =ᶠ[𝓝 s] (fun t => DD (z t)) := by
      filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with t ht
      simp [DD, ht]
    exact hd.congr_of_eventuallyEq hev.symm

private lemma Dp_contAt {w : ℂ} (hw : 0 < w.im) : ContinuousAt Dp w := by
  have h1 : ContinuousAt Complex.arg w := Complex.continuousAt_arg (Or.inr hw.ne')
  have h2 : ContinuousAt (fun x : ℂ => Complex.arg (1 - x)) w :=
    (Complex.continuousAt_arg (Or.inr (by simp; linarith))).comp
      (continuousAt_const.sub continuousAt_id)
  unfold Dp
  exact ((Fc_cont.continuousAt.comp (h1.sub h2)).sub (Fc_cont.continuousAt.comp h1)).sub
    (Fc_cont.continuousAt.comp h2.neg)

private lemma DD_contAt {w : ℂ} (hw : w.im ≠ 0) : ContinuousAt DD w := by
  have hc : ContinuousAt (fun x : ℂ => x.im) w := Complex.continuous_im.continuousAt
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have h1 : ContinuousAt (fun x => -Dp (conj x)) w :=
      ((Dp_contAt (by simpa using neg_pos.mpr hneg)).comp
        (Complex.continuous_conj.continuousAt)).neg
    refine h1.congr ?_
    filter_upwards [hc.eventually (Iio_mem_nhds hneg)] with t ht
    simp [DD, ht, not_lt.mpr ht.le]
  · refine (Dp_contAt hpos).congr ?_
    filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with t ht
    simp [DD, ht]

private lemma DD_zero : DD 0 = 0 := by simp [DD]

private lemma DD_real {z : ℂ} (h : z.im = 0) : DD z = 0 := by simp [DD, h]

private lemma DD_conj (z : ℂ) : DD (conj z) = -DD z := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [DD, h, not_lt.mpr h.le]
  · simp [DD, h]
  · simp [DD, h, not_lt.mpr h.le]

private lemma Dp_one_sub_conj {z : ℂ} (hz : 0 < z.im) : Dp (1 - conj z) = Dp z := by
  have h1 : (1 - z).im ≠ 0 := by simp; linarith
  have e1 : 1 - conj z = conj (1 - z) := by simp
  have e2 : 1 - (1 - conj z) = conj z := by ring
  unfold Dp
  rw [e2, e1, arg_conj' h1, arg_conj' hz.ne', neg_neg]
  rw [show -Complex.arg (1 - z) - -Complex.arg z = Complex.arg z - Complex.arg (1 - z) by ring]
  ring

private lemma DD_one_sub (z : ℂ) : DD (1 - z) = -DD z := by
  have pos : ∀ z : ℂ, 0 < z.im → DD (1 - z) = -DD z := by
    intro z hz
    have h1 : (1 - z).im < 0 := by simp; linarith
    have e1 : conj (1 - z) = 1 - conj z := by simp
    simp only [DD, h1, hz, ite_true, not_lt.mpr h1.le, ite_false, e1, Dp_one_sub_conj hz]
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h' : 0 < (1 - z).im := by simp; linarith
    have := pos (1 - z) h'
    rw [sub_sub_cancel] at this
    linarith
  · rw [DD_real h, DD_real (by simp [h])]; simp
  · exact pos z h

private lemma Fc_pi_sub (x : ℝ) : Fc (π - x) = -Fc x := by
  have hpi : Fc π = 0 := by
    have h := intervalIntegral.integral_add (μ := volume) (a := 0) (b := π)
      (f := fun _ : ℝ => log 2) (g := fun t => log (sin t)) intervalIntegrable_const
      intervalIntegrable_log_sin
    unfold Fc lsin
    rw [h, integral_log_sin_zero_pi]
    simp; ring
  have hadd := intervalIntegral.integral_add_adjacent_intervals (lsin_ii 0 (π - x)) (lsin_ii (π - x) π)
  have hsub : ∫ t in (π - x)..π, lsin t = Fc x := by
    have h := intervalIntegral.integral_comp_sub_left (f := lsin) (a := 0) (b := x) π
    rw [sub_zero] at h
    rw [← h]
    unfold Fc
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [lsin, Real.sin_pi_sub]
  unfold Fc at hpi hadd hsub ⊢
  linarith

private lemma Dp_inv_conj {z : ℂ} (hz : 0 < z.im) : Dp (conj z⁻¹) = Dp z := by
  obtain ⟨a1, a2, b2, b1, ab, -, -, -⟩ := angles hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hcz : conj z ≠ 0 := by simpa using hz0
  have h1 : (1 - z).im ≠ 0 := by simp; linarith
  have hw : conj z⁻¹ = (conj z)⁻¹ := by simp
  have argw : Complex.arg (conj z⁻¹) = Complex.arg z := by
    rw [hw, Complex.arg_inv]
    have : Complex.arg (conj z) ≠ π := by
      rw [arg_conj' hz.ne']; intro h; linarith
    rw [if_neg this, arg_conj' hz.ne', neg_neg]
  have e1 : 1 - conj z⁻¹ = -conj (1 - z) / conj z := by
    rw [hw]; field_simp; simp
  have hu : 0 < (conj (1 - z)).im := by simp; linarith
  have hu0 : -conj (1 - z) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have key : (Complex.arg (1 - conj z⁻¹) : Real.Angle)
      = ((Complex.arg z - Complex.arg (1 - z) - π : ℝ) : Real.Angle) := by
    rw [e1, Complex.arg_div_coe_angle hu0 hcz, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu,
      arg_conj' h1, arg_conj' hz.ne', ← Real.Angle.coe_sub]
    congr 1; ring
  have key2 : Complex.arg (1 - conj z⁻¹) = Complex.arg z - Complex.arg (1 - z) - π := by
    have := congrArg Real.Angle.toReal key
    rwa [Complex.arg_coe_angle_toReal_eq_arg,
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩] at this
  unfold Dp
  rw [argw, key2]
  have f1 := Fc_pi_sub (-Complex.arg (1 - z))
  have f2 := Fc_pi_sub (Complex.arg z - Complex.arg (1 - z))
  rw [show Complex.arg z - (Complex.arg z - Complex.arg (1 - z) - π) = π - -Complex.arg (1 - z) by ring,
    show -(Complex.arg z - Complex.arg (1 - z) - π) = π - (Complex.arg z - Complex.arg (1 - z)) by ring,
    f1, f2]
  ring

private lemma DD_inv (z : ℂ) : DD z⁻¹ = -DD z := by
  have pos : ∀ z : ℂ, 0 < z.im → DD z⁻¹ = -DD z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have h1 : z⁻¹.im < 0 := by
      rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hz0)
    simp only [DD, h1, hz, ite_true, not_lt.mpr h1.le, ite_false, Dp_inv_conj hz]
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hz0 : z ≠ 0 := fun h' => by simp [h'] at h
    have h' : 0 < z⁻¹.im := by
      rw [Complex.inv_im]; exact div_pos (by linarith) (Complex.normSq_pos.mpr hz0)
    have := pos z⁻¹ h'
    rw [inv_inv] at this
    linarith
  · rw [DD_real h, DD_real (by simp [Complex.inv_im, h])]; simp
  · exact pos z h

private lemma Dp_small {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : ℂ, 0 < w.im →
    |Complex.arg (1 - w)| < δ → |Dp w| < ε := by
  have hu : UniformContinuousOn Fc (Icc 0 π) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Fc_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hF⟩ := hu (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun w hw hsm => ?_⟩
  obtain ⟨a1, a2, b2, b1, ab, -, -, -⟩ := angles hw
  have m1 : Complex.arg w - Complex.arg (1 - w) ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  have m2 : Complex.arg w ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  have m3 : -Complex.arg (1 - w) ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  have m4 : (0:ℝ) ∈ Icc 0 π := ⟨le_refl _, Real.pi_pos.le⟩
  have d1 := hF _ m1 _ m2 (by rw [Real.dist_eq]; rw [abs_lt] at hsm ⊢; constructor <;> linarith)
  have d2 := hF _ m3 _ m4 (by rw [Real.dist_eq]; rw [abs_lt] at hsm ⊢; constructor <;> linarith)
  rw [Real.dist_eq] at d1 d2
  rw [Fc_zero, sub_zero] at d2
  unfold Dp
  rw [abs_lt] at d1 d2 ⊢
  constructor <;> linarith

private lemma DD_tendsto0 : Tendsto DD (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := Dp_small hε
  have hA : Tendsto (fun x : ℂ => Complex.arg (1 - x)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun x : ℂ => Complex.arg (1 - x)) 0 :=
      (Complex.continuousAt_arg (by simp [Complex.slitPlane])).comp
        (continuousAt_const.sub continuousAt_id)
    have := h1.tendsto
    simpa using this
  filter_upwards [(Metric.tendsto_nhds.mp hA) δ hδ] with x hx
  rw [Real.dist_eq, sub_zero] at hx
  rw [Real.dist_eq, sub_zero]
  rcases lt_trichotomy x.im 0 with h | h | h
  · have hc : 0 < (conj x).im := by simpa using h
    have h1 : (1 - x).im ≠ 0 := by simp; linarith
    have e : Complex.arg (1 - conj x) = -Complex.arg (1 - x) := by
      rw [show 1 - conj x = conj (1 - x) by simp, arg_conj' h1]
    have := hD (conj x) hc (by rw [e, abs_neg]; exact hx)
    simp only [DD, h, not_lt.mpr h.le, ite_true, ite_false]
    rwa [abs_neg]
  · rw [DD_real h]; simpa using hε
  · simp only [DD, h, ite_true]
    exact hD x h hx

private lemma DD_tendsto1 : Tendsto DD (𝓝 1) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℂ => 1 - x) (𝓝 1) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1:ℂ))).sub (tendsto_id (x := 𝓝 (1:ℂ)))
    simpa using this
  have := (DD_tendsto0.comp h1).neg
  simp only [neg_zero] at this
  refine this.congr (fun x => ?_)
  simp [DD_one_sub]

private lemma im_ofReal_div (m : ℝ) (a : ℂ) : ((m : ℂ) / a).im = -(m * a.im) / Complex.normSq a := by
  simp [Complex.div_im]; ring

private lemma sub_ne_of_im {a : ℂ} (ha : a.im ≠ 0) (m : ℝ) : (m : ℂ) - a ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact ha (by linarith)

private lemma cont_im_inv {a : ℂ} (ha : a.im ≠ 0) : Continuous (fun m : ℝ => (1 / ((m : ℂ) - a)).im) :=
  by
  have h1 : Continuous (fun m : ℝ => (m : ℂ) - a) := by fun_prop
  have h2 : Continuous (fun m : ℝ => ((m : ℂ) - a)⁻¹) := h1.inv₀ (fun m => sub_ne_of_im ha m)
  simp only [one_div]
  exact Complex.continuous_im.comp h2

private lemma hasDerivAt_argsub {a : ℂ} (ha : a.im ≠ 0) (m : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.arg ((t : ℂ) - a)) (1 / ((m : ℂ) - a)).im m := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) - a) 1 m := by
    simpa using ((hasDerivAt_id m).ofReal_comp).sub_const a
  exact hasDerivAt_arg_comp h (Or.inr (by simp; exact fun h' => ha (by linarith)))

private lemma contAt_argsub {a : ℂ} (ha : a.im ≠ 0) (m : ℝ) :
    ContinuousAt (fun t : ℝ => Complex.arg ((t : ℂ) - a)) m :=
  (hasDerivAt_argsub ha m).continuousAt

private lemma J1 {a : ℂ} (ha : a.im ≠ 0) :
    ∫ m in (0:ℝ)..1, log m * (1 / ((m : ℂ) - a)).im
      = DD (1 / a) + log ‖a‖ * (Complex.arg (1 - a) - Complex.arg (-a)) := by
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set G : ℝ → ℝ := fun m => DD ((m : ℂ) / a) + log ‖a‖ * Complex.arg ((m : ℂ) - a) with hG
  have hz : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) / a) (1 / a) t := by
    intro t; simpa using ((hasDerivAt_id t).ofReal_comp).div_const a
  have him : ∀ t : ℝ, t ≠ 0 → ((t : ℂ) / a).im ≠ 0 := by
    intro t ht; rw [im_ofReal_div]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht ha)) (Complex.normSq_pos.mpr ha0).ne'
  have hcont : ContinuousOn G (Icc 0 1) := by
    intro m hm
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.add ?_ (continuousAt_const.mul (contAt_argsub ha m))
    by_cases h0 : m = 0
    · subst h0
      have h1 : Tendsto (fun t : ℝ => (t : ℂ) / a) (𝓝 0) (𝓝 0) := by
        have := ((hz 0).continuousAt).tendsto; simpa using this
      have e : DD (((0:ℝ):ℂ) / a) = 0 := by simp [DD_zero]
      have : Tendsto (fun t : ℝ => DD ((t:ℂ)/a)) (𝓝 0) (𝓝 (DD (((0:ℝ):ℂ)/a))) := by
        rw [e]; exact DD_tendsto0.comp h1
      exact this
    · exact ContinuousAt.comp (f := fun t : ℝ => (t:ℂ) / a) (DD_contAt (him m h0)) (hz m).continuousAt
  have hderiv : ∀ m ∈ Ioo (0:ℝ) 1, HasDerivAt G (log m * (1 / ((m : ℂ) - a)).im) m := by
    intro m hm
    have hm0 : m ≠ 0 := hm.1.ne'
    have h1 := hasDerivAt_DD (hz m) (him m hm0)
    have h2 := (hasDerivAt_argsub ha m).const_mul (log ‖a‖)
    convert h1.add h2 using 1
    have hma : (m : ℂ) - a ≠ 0 := sub_ne_of_im ha m
    have hma' : a - (m : ℂ) ≠ 0 := fun h => hma (by rw [← neg_sub, h, neg_zero])
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
    have e1 : ((1 : ℂ) / a / ((m : ℂ) / a)).im = 0 := by
      rw [show (1 : ℂ) / a / ((m : ℂ) / a) = ((1 / m : ℝ) : ℂ) by push_cast; field_simp]
      exact Complex.ofReal_im _
    have e2 : (1 : ℂ) / a / (1 - (m : ℂ) / a) = -(1 / ((m : ℂ) - a)) := by
      field_simp
      rw [show (a - (m:ℂ)) = -((m:ℂ) - a) by ring]
      field_simp
    have e3 : Lg ((m : ℂ) / a) = log m - log ‖a‖ := by
      simp only [Lg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm.1]
      exact Real.log_div hm0 hna.ne'
    simp only [dD, e1, e2, e3, Complex.neg_im]
    ring
  have hint : IntervalIntegrable (fun m : ℝ => log m * (1 / ((m : ℂ) - a)).im) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn (cont_im_inv ha).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp only [hG, Complex.ofReal_one, Complex.ofReal_zero, zero_div, DD_zero, zero_sub]
  ring

private lemma J2 {a : ℂ} (ha : a.im ≠ 0) :
    ∫ m in (0:ℝ)..1, log (1 - m) * (1 / ((m : ℂ) - a)).im
      = -DD (1 / (1 - a)) + log ‖1 - a‖ * (Complex.arg (1 - a) - Complex.arg (-a)) := by
  have hb : (1 - a).im ≠ 0 := by simp; exact ha
  have hb0 : 1 - a ≠ 0 := fun h => hb (by simp [h])
  have hnb : 0 < ‖1 - a‖ := norm_pos_iff.mpr hb0
  set G : ℝ → ℝ := fun m => DD ((1 - (m : ℂ)) / (1 - a)) + log ‖1 - a‖ * Complex.arg ((m : ℂ) - a)
    with hG
  have hz : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) / (1 - a)) (-1 / (1 - a)) t := by
    intro t
    have := ((hasDerivAt_const t (1:ℂ)).sub ((hasDerivAt_id t).ofReal_comp)).div_const (1 - a)
    simpa using this
  have him : ∀ t : ℝ, t ≠ 1 → ((1 - (t : ℂ)) / (1 - a)).im ≠ 0 := by
    intro t ht
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, im_ofReal_div]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) hb))
      (Complex.normSq_pos.mpr hb0).ne'
  have hcont : ContinuousOn G (Icc 0 1) := by
    intro m hm
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.add ?_ (continuousAt_const.mul (contAt_argsub ha m))
    by_cases h1 : m = 1
    · subst h1
      have h1 : Tendsto (fun t : ℝ => (1 - (t : ℂ)) / (1 - a)) (𝓝 1) (𝓝 0) := by
        have := ((hz 1).continuousAt).tendsto; simpa using this
      have e : DD ((1 - ((1:ℝ):ℂ)) / (1 - a)) = 0 := by simp [DD_zero]
      have : Tendsto (fun t : ℝ => DD ((1 - (t:ℂ)) / (1 - a))) (𝓝 1)
          (𝓝 (DD ((1 - ((1:ℝ):ℂ)) / (1 - a)))) := by
        rw [e]; exact DD_tendsto0.comp h1
      exact this
    · exact ContinuousAt.comp (f := fun t : ℝ => (1 - (t:ℂ)) / (1 - a)) (DD_contAt (him m h1))
        (hz m).continuousAt
  have hderiv : ∀ m ∈ Ioo (0:ℝ) 1, HasDerivAt G (log (1 - m) * (1 / ((m : ℂ) - a)).im) m := by
    intro m hm
    have hm1 : m ≠ 1 := hm.2.ne
    have hm1' : 0 < 1 - m := by linarith [hm.2]
    have h1 := hasDerivAt_DD (hz m) (him m hm1)
    have h2 := (hasDerivAt_argsub ha m).const_mul (log ‖1 - a‖)
    convert h1.add h2 using 1
    have hma : (m : ℂ) - a ≠ 0 := sub_ne_of_im ha m
    have hmc : (1 - (m : ℂ)) ≠ 0 := by
      rw [show (1 - (m : ℂ)) = ((1 - m : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast hm1'.ne'
    have e1 : (-1 / (1 - a) / ((1 - (m : ℂ)) / (1 - a))).im = 0 := by
      rw [show -1 / (1 - a) / ((1 - (m : ℂ)) / (1 - a)) = ((-1 / (1 - m) : ℝ) : ℂ) by
        push_cast; field_simp]
      exact Complex.ofReal_im _
    have e2 : -1 / (1 - a) / (1 - (1 - (m : ℂ)) / (1 - a)) = -(1 / ((m : ℂ) - a)) := by
      field_simp
      rw [show (1 - a - (1 - (m:ℂ))) = ((m:ℂ) - a) by ring]
      field_simp
    have e3 : Lg ((1 - (m : ℂ)) / (1 - a)) = log (1 - m) - log ‖1 - a‖ := by
      rw [show (1 - (m : ℂ)) = ((1 - m : ℝ) : ℂ) by push_cast; ring]
      simp only [Lg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm1']
      exact Real.log_div hm1'.ne' hnb.ne'
    simp only [dD, e1, e2, e3, Complex.neg_im]
    ring
  have hl : IntervalIntegrable (fun m : ℝ => log (1 - m)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  have hint : IntervalIntegrable (fun m : ℝ => log (1 - m) * (1 / ((m : ℂ) - a)).im) volume 0 1 :=
    hl.mul_continuousOn (cont_im_inv ha).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp only [hG, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, sub_self, zero_div, DD_zero,
    zero_sub, one_div]
  ring

/-! ## Special values -/

private lemma Kc_hasSum :
    HasSum (fun n : ℕ => 1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) Kc := by
  have hs : Summable (fun n : ℕ => 1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) := by
    have h0 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa using this
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h0
    · have : 1 / (3 * (n : ℝ) + 2) ^ 2 ≤ 1 / (3 * (n : ℝ) + 1) ^ 2 := by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        apply one_div_le_one_div_of_le (by positivity); nlinarith
      linarith
    · have h1 : 0 ≤ 1 / (3 * (n : ℝ) + 2) ^ 2 := by positivity
      have h2 : 1 / (3 * (n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        apply one_div_le_one_div_of_le (by positivity); nlinarith
      linarith
  exact hs.hasSum

private lemma int_log_q1 : ∫ t in (0:ℝ)..1, log t / (t ^ 2 + t + 1) = -Kc := by
  have hφ : ∀ n : ℕ, ∫ t in (0:ℝ)..1, (-(t ^ (3 * n) * (1 - t))) * log t
      = 1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2 := by
    intro n
    have e : (fun t : ℝ => (-(t ^ (3 * n) * (1 - t))) * log t)
        = fun t => t ^ (3 * n + 1) * log t - t ^ (3 * n) * log t := by ext t; ring
    rw [e, intervalIntegral.integral_sub
      (intervalIntegrable_cont_mul_log (f := fun t => t ^ (3 * n + 1)) (by fun_prop))
      (intervalIntegrable_cont_mul_log (f := fun t => t ^ (3 * n)) (by fun_prop)),
      integral_pow_mul_log, integral_pow_mul_log]
    push_cast; ring
  have key := hasSum_integral_of_nonneg (fun _ => (1:ℝ))
    (fun n t => (-(t ^ (3 * n) * (1 - t))) * log t) (fun t => -(log t / (t ^ 2 + t + 1)))
    (fun n t ht => mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (mul_nonneg (pow_nonneg ht.1.le _) (by linarith [ht.2])))
      (Real.log_nonpos ht.1.le ht.2))
    (fun n => intervalIntegrable_cont_mul_log (f := fun t => -(t ^ (3 * n) * (1 - t))) (by fun_prop))
    (by refine Kc_hasSum.summable.congr (fun n => ?_); simp only [abs_one, one_mul]; rw [hφ])
    (fun t ht => by
      have h3 : t ^ 3 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
      have hg := (hasSum_geometric_of_lt_one (pow_nonneg ht.1.le 3) h3).mul_right
        ((-(1 - t)) * log t)
      convert hg using 1
      · ext n; rw [pow_mul]; ring
      · have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
        have h2 : t ^ 2 + t + 1 ≠ 0 := by nlinarith [ht.1]
        rw [show (1 - t ^ 3) = (1 - t) * (t ^ 2 + t + 1) by ring]
        field_simp)
  simp only [hφ, one_mul] at key
  have := key.unique Kc_hasSum
  rw [intervalIntegral.integral_neg] at this
  linarith

private lemma int_tlog_q2 : ∫ t in (0:ℝ)..1, t * log t / (t ^ 4 + t ^ 2 + 1) = -Kc / 4 := by
  have hφ : ∀ n : ℕ, ∫ t in (0:ℝ)..1, (-(t ^ (6 * n + 1) * (1 - t ^ 2))) * log t
      = (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) / 4 := by
    intro n
    have e : (fun t : ℝ => (-(t ^ (6 * n + 1) * (1 - t ^ 2))) * log t)
        = fun t => t ^ (6 * n + 3) * log t - t ^ (6 * n + 1) * log t := by ext t; ring
    rw [e, intervalIntegral.integral_sub
      (intervalIntegrable_cont_mul_log (f := fun t => t ^ (6 * n + 3)) (by fun_prop))
      (intervalIntegrable_cont_mul_log (f := fun t => t ^ (6 * n + 1)) (by fun_prop)),
      integral_pow_mul_log, integral_pow_mul_log]
    push_cast
    have h1 : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : (6 * (n : ℝ) + 3 + 1) ≠ 0 := by positivity
    have h4 : (6 * (n : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring
  have key := hasSum_integral_of_nonneg (fun _ => (1:ℝ))
    (fun n t => (-(t ^ (6 * n + 1) * (1 - t ^ 2))) * log t)
    (fun t => -(t * log t / (t ^ 4 + t ^ 2 + 1)))
    (fun n t ht => mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (mul_nonneg (pow_nonneg ht.1.le _) (by nlinarith [ht.2, ht.1])))
      (Real.log_nonpos ht.1.le ht.2))
    (fun n => intervalIntegrable_cont_mul_log (f := fun t => -(t ^ (6 * n + 1) * (1 - t ^ 2)))
      (by fun_prop))
    (by
      refine (Kc_hasSum.summable.div_const 4).congr (fun n => ?_)
      simp only [abs_one, one_mul]; rw [hφ])
    (fun t ht => by
      have h6 : t ^ 6 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
      have hg := (hasSum_geometric_of_lt_one (pow_nonneg ht.1.le 6) h6).mul_right
        ((-(t * (1 - t ^ 2))) * log t)
      convert hg using 1
      · ext n; rw [pow_succ, pow_mul]; ring
      · have h1 : (1 - t ^ 2) ≠ 0 := by nlinarith [ht.2, ht.1]
        have h2 : t ^ 4 + t ^ 2 + 1 ≠ 0 := by positivity
        rw [show (1 - t ^ 6) = (1 - t ^ 2) * (t ^ 4 + t ^ 2 + 1) by ring]
        field_simp)
  simp only [hφ, one_mul] at key
  have := key.unique (Kc_hasSum.div_const 4)
  rw [intervalIntegral.integral_neg] at this
  linarith

private lemma int_log_q3 : ∫ t in (0:ℝ)..1, log t / (t ^ 2 - t + 1) = -(3 / 2) * Kc := by
  have e : (fun t : ℝ => log t / (t ^ 2 - t + 1))
      = fun t => log t / (t ^ 2 + t + 1) + 2 * (t * log t / (t ^ 4 + t ^ 2 + 1)) := by
    ext t
    have h1 : t ^ 2 - t + 1 ≠ 0 := by nlinarith [sq_nonneg (t - 1/2)]
    have h2 : t ^ 2 + t + 1 ≠ 0 := by nlinarith [sq_nonneg (t + 1/2)]
    have k : 1 / (t ^ 2 - t + 1)
        = 1 / (t ^ 2 + t + 1) + 2 * t / ((t ^ 2 + t + 1) * (t ^ 2 - t + 1)) := by
      rw [div_add_div _ _ h2 (mul_ne_zero h2 h1),
        div_eq_div_iff h1 (mul_ne_zero h2 (mul_ne_zero h2 h1))]
      ring
    calc log t / (t ^ 2 - t + 1) = log t * (1 / (t ^ 2 - t + 1)) := by ring
      _ = log t * (1 / (t ^ 2 + t + 1) + 2 * t / ((t ^ 2 + t + 1) * (t ^ 2 - t + 1))) := by rw [k]
      _ = _ := by rw [show t ^ 4 + t ^ 2 + 1 = (t ^ 2 + t + 1) * (t ^ 2 - t + 1) by ring]; ring
  have i1 : IntervalIntegrable (fun t : ℝ => log t / (t ^ 2 + t + 1)) volume 0 1 := by
    have := intervalIntegrable_cont_mul_log (f := fun t : ℝ => 1 / (t ^ 2 + t + 1))
      (Continuous.div continuous_const (by fun_prop) (fun t => by nlinarith [sq_nonneg (t + 1/2)]))
    refine this.congr (fun t _ => ?_); ring
  have i2 : IntervalIntegrable (fun t : ℝ => 2 * (t * log t / (t ^ 4 + t ^ 2 + 1))) volume 0 1 := by
    have := intervalIntegrable_cont_mul_log (f := fun t : ℝ => 2 * t / (t ^ 4 + t ^ 2 + 1))
      (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))
    refine this.congr (fun t _ => ?_); ring
  rw [e, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, int_log_q1,
    int_tlog_q2]
  ring

private lemma inv_sub_im (m x y : ℝ) :
    (1 / ((m : ℂ) - (⟨x, y⟩ : ℂ))).im = y / ((m - x) ^ 2 + y ^ 2) := by
  simp [Complex.normSq_apply]; ring

private noncomputable def omg : ℂ := ⟨-1/2, √3/2⟩
private noncomputable def zet : ℂ := ⟨1/2, √3/2⟩

private lemma s3sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma s3pos : (0 : ℝ) < √3 := by positivity

private lemma norm_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  have h2 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; nlinarith
  have := norm_nonneg (⟨x, y⟩ : ℂ)
  nlinarith

private lemma inv_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : 1 / (⟨x, y⟩ : ℂ) = ⟨x, -y⟩ := by
  have hn : Complex.normSq ⟨x, y⟩ = 1 := by rw [Complex.normSq_mk]; nlinarith
  apply Complex.ext <;> simp [hn]

private lemma DD_omg : DD omg = √3 / 2 * Kc := by
  have hu : (-1/2 : ℝ) ^ 2 + (√3/2) ^ 2 = 1 := by linear_combination s3sq / 4
  have h := J1 (a := omg) (by simp [omg])
  rw [omg, norm_unit hu, Real.log_one, zero_mul, add_zero, inv_unit hu] at h
  have e : ∀ m : ℝ, log m * (1 / ((m : ℂ) - (⟨-1/2, √3/2⟩ : ℂ))).im
      = √3 / 2 * (log m / (m ^ 2 + m + 1)) := by
    intro m
    rw [inv_sub_im, div_pow, s3sq]
    have : (m - -1/2) ^ 2 + 3 / 2 ^ 2 = m ^ 2 + m + 1 := by ring
    rw [this]; ring
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul, int_log_q1] at h
  have hc := DD_conj omg
  rw [show conj omg = (⟨-1/2, -(√3/2)⟩ : ℂ) by apply Complex.ext <;> simp [omg]] at hc
  linarith

private lemma DD_zet : DD zet = 3 * √3 / 4 * Kc := by
  have hu : (1/2 : ℝ) ^ 2 + (-(√3/2)) ^ 2 = 1 := by linear_combination s3sq / 4
  have h := J1 (a := ⟨1/2, -(√3/2)⟩) (by simp)
  rw [norm_unit hu, Real.log_one, zero_mul, add_zero, inv_unit hu, neg_neg] at h
  have e : ∀ m : ℝ, log m * (1 / ((m : ℂ) - (⟨1/2, -(√3/2)⟩ : ℂ))).im
      = -(√3 / 2) * (log m / (m ^ 2 - m + 1)) := by
    intro m
    rw [inv_sub_im, neg_sq, div_pow, s3sq]
    have : (m - 1/2) ^ 2 + 3 / 2 ^ 2 = m ^ 2 - m + 1 := by ring
    rw [this]; ring
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul, int_log_q3] at h
  rw [zet, ← h]; ring

/-! ## Five-term relation along a path -/

private lemma dD_eq (w w' : ℂ) :
    dD w w' = (-((Lg (1 - w) : ℂ)) * (w' / w) - (Lg w : ℂ) * (w' / (1 - w))).im := by
  simp only [dD, Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma Lg_div {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : Lg (u / v) = Lg u - Lg v := by
  simp only [Lg, norm_div]
  exact Real.log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)

private lemma Lg_mul {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : Lg (u * v) = Lg u + Lg v := by
  simp only [Lg, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)

private lemma five_alg (P d x : ℂ) (hx : x ≠ 0) (hx1 : 1 - x ≠ 0) (hxP : x - P ≠ 0) (hP0 : P ≠ 0)
    (hP1 : 1 - P ≠ 0) :
    dD x d + dD (P / x) (-P * d / x ^ 2) + dD ((1 - x) / (1 - P)) (-d / (1 - P))
      + dD ((x - P) / (x * (1 - P))) (P * d / (x ^ 2 * (1 - P))) = 0 := by
  have e2 : 1 - P / x = (x - P) / x := by field_simp
  have e3 : 1 - (1 - x) / (1 - P) = (x - P) / (1 - P) := by field_simp; ring
  have e4 : 1 - (x - P) / (x * (1 - P)) = P * (1 - x) / (x * (1 - P)) := by field_simp; ring
  have l2 : Lg (P / x) = Lg P - Lg x := Lg_div hP0 hx
  have l2' : Lg (1 - P / x) = Lg (x - P) - Lg x := by rw [e2]; exact Lg_div hxP hx
  have l3 : Lg ((1 - x) / (1 - P)) = Lg (1 - x) - Lg (1 - P) := Lg_div hx1 hP1
  have l3' : Lg (1 - (1 - x) / (1 - P)) = Lg (x - P) - Lg (1 - P) := by
    rw [e3]; exact Lg_div hxP hP1
  have l4 : Lg ((x - P) / (x * (1 - P))) = Lg (x - P) - (Lg x + Lg (1 - P)) := by
    rw [Lg_div hxP (mul_ne_zero hx hP1), Lg_mul hx hP1]
  have l4' : Lg (1 - (x - P) / (x * (1 - P))) = Lg P + Lg (1 - x) - (Lg x + Lg (1 - P)) := by
    rw [e4, Lg_div (mul_ne_zero hP0 hx1) (mul_ne_zero hx hP1), Lg_mul hP0 hx1, Lg_mul hx hP1]
  have q2 : -P * d / x ^ 2 / (P / x) = -d / x := by field_simp
  have q2' : -P * d / x ^ 2 / (1 - P / x) = -P * d / (x * (x - P)) := by rw [e2]; field_simp
  have q3 : -d / (1 - P) / ((1 - x) / (1 - P)) = -d / (1 - x) := by field_simp
  have q3' : -d / (1 - P) / (1 - (1 - x) / (1 - P)) = -d / (x - P) := by rw [e3]; field_simp
  have q4 : P * d / (x ^ 2 * (1 - P)) / ((x - P) / (x * (1 - P))) = P * d / (x * (x - P)) := by
    field_simp
  have q4' : P * d / (x ^ 2 * (1 - P)) / (1 - (x - P) / (x * (1 - P))) = d / (x * (1 - x)) := by
    rw [e4]; field_simp
  rw [dD_eq, dD_eq, dD_eq, dD_eq, l2, l2', l3, l3', l4, l4', q2, q2', q3, q3', q4, q4',
    ← Complex.add_im, ← Complex.add_im, ← Complex.add_im]
  have hfin : -((Lg (1 - x) : ℝ) : ℂ) * (d / x) - ((Lg x : ℝ) : ℂ) * (d / (1 - x))
      + (-((Lg (x - P) - Lg x : ℝ) : ℂ) * (-d / x) - ((Lg P - Lg x : ℝ) : ℂ) * (-P * d / (x * (x - P))))
      + (-((Lg (x - P) - Lg (1 - P) : ℝ) : ℂ) * (-d / (1 - x))
          - ((Lg (1 - x) - Lg (1 - P) : ℝ) : ℂ) * (-d / (x - P)))
      + (-((Lg P + Lg (1 - x) - (Lg x + Lg (1 - P)) : ℝ) : ℂ) * (P * d / (x * (x - P)))
          - ((Lg (x - P) - (Lg x + Lg (1 - P)) : ℝ) : ℂ) * (d / (x * (1 - x)))) = 0 := by
    push_cast
    field_simp
    ring
  rw [hfin, Complex.zero_im]

private lemma im_div_ne {u v : ℂ} (hv : v ≠ 0) (h : u.im * v.re - u.re * v.im ≠ 0) :
    (u / v).im ≠ 0 := by
  rw [Complex.div_im, ← sub_div]; exact div_ne_zero h (Complex.normSq_pos.mpr hv).ne'

private lemma ne_zero_of_im {u : ℂ} (h : u.im ≠ 0) : u ≠ 0 := fun h' => h (by simp [h'])

private lemma contAt_DD_comp {z : ℝ → ℂ} {s : ℝ} (hz : ContinuousAt z s)
    (h : (z s).im ≠ 0 ∨ z s = 0 ∨ z s = 1) : ContinuousAt (fun t => DD (z t)) s := by
  rcases h with h | h | h
  · exact ContinuousAt.comp (f := z) (DD_contAt h) hz
  · have hz' : Tendsto z (𝓝 s) (𝓝 0) := by rw [← h]; exact hz
    have : Tendsto (fun t => DD (z t)) (𝓝 s) (𝓝 (DD (z s))) := by
      rw [h, DD_zero]; exact DD_tendsto0.comp hz'
    exact this
  · have hz' : Tendsto z (𝓝 s) (𝓝 1) := by rw [← h]; exact hz
    have : Tendsto (fun t => DD (z t)) (𝓝 s) (𝓝 (DD (z s))) := by
      rw [h, DD_real (by simp)]; exact DD_tendsto1.comp hz'
    exact this

private lemma lin_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < (1 - s) * a + s * b := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simpa using ha
  · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 hs.2) ha.le]

private lemma five_path (P xa xb : ℂ) (hab : xa * xb = P) (hP : P.im ≠ 0) (hP1 : P ≠ 1)
    (h1 : 0 < P.im * xa.im) (h2 : xb.im ≠ 0) (h3 : ((xa - P) / (1 - P)).im ≠ 0)
    (h4 : 0 < (((xa - P) / (1 - P)) * conj P).im * (((xa - P) / (1 - P)) * conj xa).im) :
    DD xa + DD xb + DD ((1 - xa) / (1 - P)) + DD ((1 - xb) / (1 - P)) = DD P := by
  have hP0 : P ≠ 0 := ne_zero_of_im hP
  have hP1' : 1 - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hP1)
  have hxa0 : xa ≠ 0 := by intro h; rw [h] at h1; simp at h1
  set d := xa - P with hd
  set e := d / (1 - P) with he
  set x : ℝ → ℂ := fun s => P + (s : ℂ) * d with hx
  have xre : ∀ s : ℝ, (x s).re = (1 - s) * P.re + s * xa.re := by intro s; simp [hx, hd]; ring
  have xim : ∀ s : ℝ, (x s).im = (1 - s) * P.im + s * xa.im := by intro s; simp [hx, hd]; ring
  have nx : ∀ s ∈ Icc (0:ℝ) 1, (x s).im ≠ 0 := by
    intro s hs; rw [xim]; intro h0
    have : 0 < P.im * ((1 - s) * P.im + s * xa.im) := by
      have hp2 : 0 < P.im ^ 2 := by positivity
      have := lin_pos hp2 h1 hs
      nlinarith
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have nx0 : ∀ s ∈ Icc (0:ℝ) 1, x s ≠ 0 := fun s hs => ne_zero_of_im (nx s hs)
  have hxb : xb = P / xa := by rw [← hab]; field_simp
  have hK : P.im * xa.re - P.re * xa.im ≠ 0 := by
    intro hK0; apply h2; rw [hxb, Complex.div_im, ← sub_div, hK0, zero_div]
  have n2 : ∀ s ∈ Ioc (0:ℝ) 1, (P / x s).im ≠ 0 := by
    intro s hs
    apply im_div_ne (nx0 s ⟨hs.1.le, hs.2⟩)
    rw [xre, xim]
    have : P.im * ((1 - s) * P.re + s * xa.re) - P.re * ((1 - s) * P.im + s * xa.im)
        = s * (P.im * xa.re - P.re * xa.im) := by ring
    rw [this]; exact mul_ne_zero hs.1.ne' hK
  have z3e : ∀ s : ℝ, (1 - x s) / (1 - P) = 1 - (s : ℂ) * e := by
    intro s; simp only [hx, he, hd]; field_simp; ring
  have n3 : ∀ s ∈ Ioc (0:ℝ) 1, ((1 - x s) / (1 - P)).im ≠ 0 := by
    intro s hs; rw [z3e]
    simp only [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hs.1.ne' h3
  have z4e : ∀ s : ℝ, x s ≠ 0 → (x s - P) / (x s * (1 - P)) = (s : ℂ) * (e / x s) := by
    intro s hs; simp only [hx, he, hd] at hs ⊢; field_simp; ring
  set A := (e * conj P).im with hA'
  set B := (e * conj xa).im with hB'
  have hA : A = e.im * P.re - e.re * P.im := by simp [hA', Complex.mul_im]; ring
  have hB : B = e.im * xa.re - e.re * xa.im := by simp [hB', Complex.mul_im]; ring
  have n4 : ∀ s ∈ Ioc (0:ℝ) 1, ((x s - P) / (x s * (1 - P))).im ≠ 0 := by
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
    rw [z4e s (nx0 s hs'), Complex.im_ofReal_mul]
    refine mul_ne_zero hs.1.ne' (im_div_ne (nx0 s hs') ?_)
    rw [xre, xim]
    have : e.im * ((1 - s) * P.re + s * xa.re) - e.re * ((1 - s) * P.im + s * xa.im)
        = (1 - s) * A + s * B := by rw [hA, hB]; ring
    rw [this]; intro h0
    have : 0 < A * ((1 - s) * A + s * B) := by
      have hA2 : 0 < A ^ 2 := by
        have : A ≠ 0 := by intro hA0; rw [hA0, zero_mul] at h4; exact lt_irrefl _ h4
        positivity
      have := lin_pos hA2 h4 hs'
      nlinarith
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  set f : ℝ → ℝ := fun s => DD (x s) + DD (P / x s) + DD ((1 - x s) / (1 - P))
    + DD ((x s - P) / (x s * (1 - P))) with hf
  have hxd : ∀ s : ℝ, HasDerivAt x d s := by
    intro s
    have := ((hasDerivAt_id s).ofReal_comp.mul_const d).const_add P
    simpa [hx] using this
  have hcont : ContinuousOn f (Icc 0 1) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have cx : ContinuousAt x s := (hxd s).continuousAt
    have c2 : ContinuousAt (fun t => P / x t) s :=
      ((hasDerivAt_const s P).div (hxd s) (nx0 s hs)).continuousAt
    have c3 : ContinuousAt (fun t => (1 - x t) / (1 - P)) s :=
      (continuousAt_const.sub cx).div_const _
    have c4 : ContinuousAt (fun t => (x t - P) / (x t * (1 - P))) s :=
      (((hxd s).sub_const P).div ((hxd s).mul_const (1 - P)) (mul_ne_zero (nx0 s hs) hP1')).continuousAt
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0
      have x0 : x 0 = P := by simp [hx]
      refine (((contAt_DD_comp cx (Or.inl (nx 0 hs))).add
        (contAt_DD_comp c2 (Or.inr (Or.inr ?_)))).add
        (contAt_DD_comp c3 (Or.inr (Or.inr ?_)))).add (contAt_DD_comp c4 (Or.inr (Or.inl ?_)))
      · simp only [x0]; field_simp
      · simp only [x0]; field_simp
      · simp only [x0, sub_self, zero_div]
    · have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hpos, hs.2⟩
      exact (((contAt_DD_comp cx (Or.inl (nx s hs))).add
        (contAt_DD_comp c2 (Or.inl (n2 s hs')))).add
        (contAt_DD_comp c3 (Or.inl (n3 s hs')))).add (contAt_DD_comp c4 (Or.inl (n4 s hs')))
  have hderiv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f 0 s := by
    intro s hs
    have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hs2 : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hx0 := nx0 s hs1
    have hx1 : 1 - x s ≠ 0 := by
      intro h; apply n3 s hs2; rw [h, zero_div, Complex.zero_im]
    have hxP : x s - P ≠ 0 := by
      intro h; apply n4 s hs2; rw [h, zero_div, Complex.zero_im]
    have p2 : HasDerivAt (fun t => P / x t) (-P * d / x s ^ 2) s :=
      ((hasDerivAt_const s P).div (hxd s) hx0).congr_deriv (by ring)
    have p3 : HasDerivAt (fun t => (1 - x t) / (1 - P)) (-d / (1 - P)) s :=
      (((hasDerivAt_const s (1:ℂ)).sub (hxd s)).div_const (1 - P)).congr_deriv (by ring)
    have p4 : HasDerivAt (fun t => (x t - P) / (x t * (1 - P))) (P * d / (x s ^ 2 * (1 - P))) s :=
      (((hxd s).sub_const P).div ((hxd s).mul_const (1 - P)) (mul_ne_zero hx0 hP1')).congr_deriv
        (by field_simp; ring)
    have d1 := hasDerivAt_DD (hxd s) (nx s hs1)
    have d2 := hasDerivAt_DD p2 (n2 s hs2)
    have d3 := hasDerivAt_DD p3 (n3 s hs2)
    have d4 := hasDerivAt_DD p4 (n4 s hs2)
    have := ((d1.add d2).add d3).add d4
    rw [five_alg P d (x s) hx0 hx1 hxP hP0 hP1'] at this
    exact this
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one hcont hderiv
  have hf01 : f 1 = f 0 := by
    have : f 1 - f 0 = 0 := by
      have := hc'.symm; rw [sub_zero, div_one] at this; exact this
    linarith
  have f1 : f 1 = DD xa + DD xb + DD ((1 - xa) / (1 - P)) + DD ((1 - xb) / (1 - P)) := by
    have x1 : x 1 = xa := by simp [hx, hd]
    simp only [hf, x1]
    rw [← hxb]
    congr 2
    rw [hxb]; field_simp
  have f0 : f 0 = DD P := by
    have x0 : x 0 = P := by simp [hx]
    simp only [hf, x0, div_self hP0, div_self hP1', sub_self, zero_div, DD_zero]
    rw [DD_real (z := 1) (by simp)]; ring
  rw [← f1, hf01, f0]

/-! ## The roots -/

private noncomputable def sg : ℝ := √((√13 / 3 + 5 / 6) / 2)
private noncomputable def tg : ℝ := -√3 / (4 * sg)
private noncomputable def u1 : ℝ := 1 / 4 + sg / 2
private noncomputable def v1 : ℝ := √3 / 12 + tg / 2

private lemma s13sq : (√13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)

private lemma s13_bounds : 3.60555 < √13 ∧ √13 < 3.60556 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma s3_bounds : 1.73205 < √3 ∧ √3 < 1.73206 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sg_sq : sg ^ 2 = (√13 / 3 + 5 / 6) / 2 :=
  Real.sq_sqrt (by positivity)

private lemma sg_bounds : 1.00875 < sg ∧ sg < 1.00877 := by
  have h := s13_bounds
  constructor
  · rw [sg, Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [sg, Real.sqrt_lt' (by norm_num)]; nlinarith

private lemma sg_pos : 0 < sg := by linarith [sg_bounds.1]

private lemma sg_tg : sg * tg = -√3 / 4 := by
  rw [tg]; field_simp [sg_pos.ne']

private lemma sg_tg_sq : sg ^ 2 - tg ^ 2 = 5 / 6 := by
  have h1 : sg ^ 2 * tg ^ 2 = 3 / 16 := by
    rw [← mul_pow, sg_tg, div_pow, neg_sq, s3sq]; norm_num
  have h2 : sg ^ 2 * (sg ^ 2 - 5 / 6) = 3 / 16 := by
    rw [sg_sq]; nlinarith [s13sq]
  have hs : sg ^ 2 ≠ 0 := pow_ne_zero 2 sg_pos.ne'
  have : sg ^ 2 * (sg ^ 2 - 5 / 6) = sg ^ 2 * tg ^ 2 := by rw [h1, h2]
  have := mul_left_cancel₀ hs this
  linarith

private lemma RR1 : u1 ^ 2 - v1 ^ 2 - u1 / 2 + √3 / 6 * v1 - 1 / 6 = 0 := by
  rw [u1, v1]; linear_combination (1/4) * sg_tg_sq + (1/144) * s3sq

private lemma RR2 : 2 * u1 * v1 - v1 / 2 - √3 / 6 * u1 + √3 / 6 = 0 := by
  rw [u1, v1]; linear_combination (1/2) * sg_tg

private lemma u1_bounds : 0.754375 < u1 ∧ u1 < 0.754385 := by
  have := sg_bounds; rw [u1]; constructor <;> linarith

private lemma tg_bounds : -0.42927 < tg ∧ tg < -0.42924 := by
  have h := sg_bounds; have h3 := s3_bounds; have hp := sg_pos
  rw [tg]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

private lemma v1_bounds : -0.0703 < v1 ∧ v1 < -0.07028 := by
  have := tg_bounds; have := s3_bounds; rw [v1]; constructor <;> linarith

/-! ## Algebra of the chain -/

private noncomputable def S3 : ℂ := ((√3 : ℝ) : ℂ)
private lemma hs3C : S3 ^ 2 = 3 := by
  simp only [S3]; rw [← Complex.ofReal_pow, s3sq]; norm_num
private noncomputable def a1 : ℂ := ⟨u1, v1⟩
private noncomputable def a2 : ℂ := ⟨1/2 - u1, √3/6 - v1⟩

private lemma a_hp : a1 + a2 = -(-1/2 - S3/6 * Complex.I) := by
  apply Complex.ext <;> simp [a1, a2, S3] <;> ring

private lemma a_hΦ1 : a1 ^ 2 + (-1/2 - S3/6 * Complex.I) * a1 + (-1/6 + S3/6 * Complex.I) = 0 := by
  apply Complex.ext
  · simp [a1, S3, sq]; linear_combination RR1
  · simp [a1, S3, sq]; linear_combination RR2

private noncomputable def X0 (z : ℂ) : ℂ := -3 * z + (-1/2 + S3/2 * Complex.I)
private noncomputable def X1 (z : ℂ) : ℂ := (3/2 + S3/2 * Complex.I) * z + 1
private noncomputable def X2 (z : ℂ) : ℂ := (-S3 * Complex.I) * z
private noncomputable def X3 (z : ℂ) : ℂ := (3/2 + S3/2 * Complex.I) * z + (1/2 - S3/2 * Complex.I)
private noncomputable def X4 (z : ℂ) : ℂ := -z + (1/2 + S3/6 * Complex.I)
private noncomputable def P0 : ℂ := -1/2 + S3/2 * Complex.I
private noncomputable def P1 : ℂ := 1/2 + S3/2 * Complex.I
private noncomputable def P2 : ℂ := 1/2 - S3/2 * Complex.I
private noncomputable def P3 : ℂ := -1/2 - S3/2 * Complex.I

private lemma lR0 (z : ℂ) : 1 - X0 z = X1 z * (1 - P0) := by
  have hs := hs3C; have hI := Complex.I_sq
  simp only [X0, X1, P0]
  linear_combination (Complex.I^2*z/4) * hs + (3*z/4) * hI

private lemma lR1 (z : ℂ) : 1 - X1 z = X2 z * (1 - P1) := by
  have hs := hs3C; have hI := Complex.I_sq
  simp only [X1, X2, P1]
  linear_combination (-Complex.I^2*z/2) * hs + (-3*z/2) * hI

private lemma lR2 (z : ℂ) : 1 - X2 z = X3 z * (1 - P2) := by
  have hs := hs3C; have hI := Complex.I_sq
  simp only [X2, X3, P2]
  linear_combination (-Complex.I^2*z/4 + Complex.I^2/4) * hs + (3/4 - 3*z/4) * hI

private lemma lR3 (z : ℂ) : 1 - X3 z = X4 z * (1 - P3) := by
  have hs := hs3C; have hI := Complex.I_sq
  simp only [X3, X4, P3]
  linear_combination (-Complex.I^2/12) * hs + (-1/4) * hI

private lemma a_hΦ2 : a2 ^ 2 + (-1/2 - S3/6 * Complex.I) * a2 + (-1/6 + S3/6 * Complex.I) = 0 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  linear_combination (-a1 + a2) * hp + (1) * hΦ1 + (0) * hs + (0) * hI

private lemma lP0 : X0 a1 * X0 a2 = P0 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X0, P0]
  linear_combination (-3*Complex.I*S3/2 + 9*a1 + 3/2) * hp + (-9) * hΦ1 + (0) * hs + (0) * hI

private lemma lP1 : X1 a1 * X1 a2 = P1 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X1, P1]
  linear_combination (Complex.I^2*S3^2*a1/4 + 3*Complex.I*S3*a1/2 + Complex.I*S3/2 + 9*a1/4 + 3/2) * hp + (-Complex.I^2*S3^2/4 - 3*Complex.I*S3/2 - 9/4) * hΦ1 + (Complex.I^3*S3/24 + 7*Complex.I^2/24) * hs + (Complex.I*S3/8 + 7/8) * hI

private lemma lP2 : X2 a1 * X2 a2 = P2 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X2, P2]
  linear_combination (Complex.I^2*S3^2*a1) * hp + (-Complex.I^2*S3^2) * hΦ1 + (Complex.I^3*S3/6 - Complex.I^2/6) * hs + (Complex.I*S3/2 - 1/2) * hI

private lemma lP3 : X3 a1 * X3 a2 = P3 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X3, P3]
  linear_combination (Complex.I^2*S3^2*a1/4 - Complex.I^2*S3^2/4 + 3*Complex.I*S3*a1/2 - Complex.I*S3/2 + 9*a1/4 + 3/4) * hp + (-Complex.I^2*S3^2/4 - 3*Complex.I*S3/2 - 9/4) * hΦ1 + (Complex.I^2/4) * hs + (3/4) * hI

private lemma lX4a1 : X4 a1 = a2 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X4]
  linear_combination (-1) * hp + (0) * hΦ1 + (0) * hs + (0) * hI

private lemma lX4a2 : X4 a2 = a1 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X4]
  linear_combination (-1) * hp + (0) * hΦ1 + (0) * hs + (0) * hI

private lemma lX0a1 : X0 a1 * (a1 - 1) = a1 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X0]
  linear_combination (0) * hp + (-3) * hΦ1 + (0) * hs + (0) * hI

private lemma lX0a2 : X0 a2 * (a2 - 1) = a2 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  simp only [X0]
  linear_combination (3*a1 - 3*a2) * hp + (-3) * hΦ1 + (0) * hs + (0) * hI

private lemma lMu1 : a1 ^ 3 * (1 - a1) = 1 / 9 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  linear_combination (0) * hp + (-Complex.I^2*S3^2/36 - Complex.I*S3*a1/6 + Complex.I*S3/6 - a1^2 + a1/2 + 1/12) * hΦ1 + (-Complex.I^3*S3*a1/216 + Complex.I^3*S3/216 + Complex.I^2*a1/24 - 7*Complex.I^2/216) * hs + (-Complex.I*S3*a1/72 + Complex.I*S3/72 + a1/8 - 7/72) * hI

private lemma lMu2 : a2 ^ 3 * (1 - a2) = 1 / 9 := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  linear_combination (-Complex.I^3*S3^3/216 + Complex.I^2*S3^2*a1/12 - Complex.I^2*S3^2*a2/36 - Complex.I^2*S3^2/72 - Complex.I*S3*a1^2/2 + Complex.I*S3*a1*a2/3 + Complex.I*S3*a1/6 - Complex.I*S3*a2^2/6 + Complex.I*S3/24 + a1^3 - a1^2*a2 - a1^2/2 + a1*a2^2 - a1/4 - a2^3 + a2^2/2 + a2/4 + 1/8) * hp + (-Complex.I^2*S3^2/12 + Complex.I*S3*a1/2 - a1^2 + a1/2 + 1/12) * hΦ1 + (-Complex.I^4*S3^2/1296 - Complex.I^4/432 + Complex.I^3*S3*a1/216 + Complex.I^3*S3/108 - Complex.I^2*a1/24 - Complex.I^2/72) * hs + (-Complex.I^2/144 + Complex.I*S3*a1/72 + Complex.I*S3/36 - a1/8 - 5/144) * hI

private lemma lW : (1 - a1) * (1 - a2) = (-1/2 - S3/2 * Complex.I) * (a1 * a2) := by
  have hs := hs3C; have hI := Complex.I_sq; have hp := a_hp; have hΦ1 := a_hΦ1
  linear_combination (Complex.I*S3*a1/2 + 3*a1/2 - 1) * hp + (-Complex.I*S3/2 - 3/2) * hΦ1 + (Complex.I^2/12) * hs + (1/4) * hI

private lemma chain_step (P : ℂ) (X Y : ℂ → ℂ) (r o : ℂ) (hR : ∀ z, 1 - X z = Y z * (1 - P))
    (hprod : X r * X o = P) (hP : P.im ≠ 0) (h1 : 0 < P.im * (X r).im) (h2 : (X o).im ≠ 0)
    (h3 : (Y r).im ≠ 0) (h4 : 0 < ((1 - Y r) * conj P).im * ((1 - Y r) * conj (X r)).im) :
    DD (X r) + DD (X o) + DD (Y r) + DD (Y o) = DD P := by
  have hP1 : P ≠ 1 := by intro h; rw [h] at hP; simp at hP
  have hP1' : 1 - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hP1)
  have e1 : ∀ z, (1 - X z) / (1 - P) = Y z := fun z => by rw [hR z]; field_simp
  have e2 : (X r - P) / (1 - P) = 1 - Y r := by
    rw [← e1 r]; field_simp; ring
  have := five_path P (X r) (X o) hprod hP hP1 h1 h2
    (by rw [e2]; simpa using h3) (by rw [e2]; exact h4)
  rwa [e1, e1] at this

private lemma sgn0_0 : P0.im * (X0 a1).im = (-3*√3*v1/2 + 3/4) := by
  have h3 := s3sq
  simp [P0, X0, X1, a1, a2, S3, map_ofNat]
  linear_combination (1/4) * h3

private lemma sgn0_1 : (X0 a2).im = (3*v1) := by
  have h3 := s3sq
  simp [P0, X0, X1, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn0_2 : (X1 a1).im = (√3*u1/2 + 3*v1/2) := by
  have h3 := s3sq
  simp [P0, X0, X1, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn0_3 : ((1 - X1 a1) * conj P0).im = (√3*u1) := by
  have h3 := s3sq
  simp [P0, X0, X1, a1, a2, S3, map_ofNat]
  linear_combination (-v1/4) * h3

private lemma sgn0_4 : ((1 - X1 a1) * conj (X0 a1)).im = (√3*(3*u1^2/2 + u1 + 3*v1^2/2)) := by
  have h3 := s3sq
  simp [P0, X0, X1, a1, a2, S3, map_ofNat]
  linear_combination (-v1/4) * h3

private lemma sgn1_0 : P1.im * (X1 a2).im = (-3*√3*v1/4 - 3*u1/4 + 3/4) := by
  have h3 := s3sq
  simp [P1, X1, X2, a1, a2, S3, map_ofNat]
  linear_combination (1/4 - u1/4) * h3

private lemma sgn1_1 : (X1 a1).im = (√3*u1/2 + 3*v1/2) := by
  have h3 := s3sq
  simp [P1, X1, X2, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn1_2 : (X2 a2).im = (√3*u1 - √3/2) := by
  have h3 := s3sq
  simp [P1, X1, X2, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn1_3 : ((1 - X2 a2) * conj P1).im = (-√3*u1/2 - 3*v1/2) := by
  have h3 := s3sq
  simp [P1, X1, X2, a1, a2, S3, map_ofNat]
  linear_combination (√3/12 - v1/2) * h3

private lemma sgn1_4 : ((1 - X2 a2) * conj (X1 a2)).im = (√3*(3*u1^2/2 - 2*u1 + 3*v1^2/2 + 1/2)) := by
  have h3 := s3sq
  simp [P1, X1, X2, a1, a2, S3, map_ofNat]
  linear_combination (√3/24 - v1/2) * h3

private lemma sgn2_0 : P2.im * (X2 a1).im = (3*u1/2) := by
  have h3 := s3sq
  simp [P2, X2, X3, a1, a2, S3, map_ofNat]
  linear_combination (u1/2) * h3

private lemma sgn2_1 : (X2 a2).im = (√3*u1 - √3/2) := by
  have h3 := s3sq
  simp [P2, X2, X3, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn2_2 : (X3 a1).im = (√3*u1/2 - √3/2 + 3*v1/2) := by
  have h3 := s3sq
  simp [P2, X2, X3, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn2_3 : ((1 - X3 a1) * conj P2).im = (-√3*u1 + √3/2) := by
  have h3 := s3sq
  simp [P2, X2, X3, a1, a2, S3, map_ofNat]
  linear_combination (v1/4) * h3

private lemma sgn2_4 : ((1 - X3 a1) * conj (X2 a1)).im = (√3*(-3*u1^2/2 + u1/2 - 3*v1^2/2) + 3*v1/2) := by
  have h3 := s3sq
  simp [P2, X2, X3, a1, a2, S3, map_ofNat]
  linear_combination (v1/2) * h3

private lemma sgn3_0 : P3.im * (X3 a2).im = (3*√3*v1/4 + 3*u1/4) := by
  have h3 := s3sq
  simp [P3, X3, X4, a1, a2, S3, map_ofNat]
  linear_combination (u1/4) * h3

private lemma sgn3_1 : (X3 a1).im = (√3*u1/2 - √3/2 + 3*v1/2) := by
  have h3 := s3sq
  simp [P3, X3, X4, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn3_2 : (X4 a2).im = (v1) := by
  simp [X4, a2, S3]

private lemma sgn3_3 : ((1 - X4 a2) * conj P3).im = (-√3*u1/2 + √3/2 + v1/2) := by
  have h3 := s3sq
  simp [P3, X3, X4, a1, a2, S3, map_ofNat]
  linear_combination (0) * h3

private lemma sgn3_4 : ((1 - X4 a2) * conj (X3 a2)).im = (√3*(-u1^2/2 + u1/2 - v1^2/2) + v1/2) := by
  have h3 := s3sq
  simp [P3, X3, X4, a1, a2, S3, map_ofNat]
  linear_combination (v1/12) * h3


private lemma S_step0 : DD (X0 a1) + DD (X0 a2) + DD (X1 a1) + DD (X1 a2) = DD P0 := by
  have hb := s3_bounds; have hu := u1_bounds; have hv := v1_bounds; have hs := s3pos
  apply chain_step P0 X0 X1 a1 a2 lR0 lP0
  · simp [P0, S3]
  · rw [sgn0_0]; nlinarith
  · rw [sgn0_1]; exact (by nlinarith : (3 * v1) < 0).ne
  · rw [sgn0_2]; exact (by nlinarith : (0:ℝ) < √3 * u1 / 2 + 3 * v1 / 2).ne'
  · rw [sgn0_3, sgn0_4]; exact mul_pos (by nlinarith) (mul_pos hs (by nlinarith))

private lemma S_step1 : DD (X1 a2) + DD (X1 a1) + DD (X2 a2) + DD (X2 a1) = DD P1 := by
  have hb := s3_bounds; have hu := u1_bounds; have hv := v1_bounds; have hs := s3pos
  apply chain_step P1 X1 X2 a2 a1 lR1 (by rw [mul_comm]; exact lP1)
  · simp [P1, S3]
  · rw [sgn1_0]; nlinarith
  · rw [sgn1_1]; exact (by nlinarith : (0:ℝ) < √3 * u1 / 2 + 3 * v1 / 2).ne'
  · rw [sgn1_2]; exact (by nlinarith : (0:ℝ) < √3 * u1 - √3 / 2).ne'
  · rw [sgn1_3, sgn1_4]
    exact mul_pos_of_neg_of_neg (by nlinarith) (mul_neg_of_pos_of_neg hs (by nlinarith))

private lemma S_step2 : DD (X2 a1) + DD (X2 a2) + DD (X3 a1) + DD (X3 a2) = DD P2 := by
  have hb := s3_bounds; have hu := u1_bounds; have hv := v1_bounds; have hs := s3pos
  apply chain_step P2 X2 X3 a1 a2 lR2 lP2
  · simp [P2, S3]
  · rw [sgn2_0]; nlinarith
  · rw [sgn2_1]; exact (by nlinarith : (0:ℝ) < √3 * u1 - √3 / 2).ne'
  · rw [sgn2_2]; exact (by nlinarith : √3 * u1 / 2 - √3 / 2 + 3 * v1 / 2 < 0).ne
  · rw [sgn2_3, sgn2_4]
    have hB : -3 * u1 ^ 2 / 2 + u1 / 2 - 3 * v1 ^ 2 / 2 < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith [mul_neg_of_pos_of_neg hs hB])

private lemma S_step3 : DD (X3 a2) + DD (X3 a1) + DD (X4 a2) + DD (X4 a1) = DD P3 := by
  have hb := s3_bounds; have hu := u1_bounds; have hv := v1_bounds; have hs := s3pos
  apply chain_step P3 X3 X4 a2 a1 lR3 (by rw [mul_comm]; exact lP3)
  · simp [P3, S3]
  · rw [sgn3_0]; nlinarith
  · rw [sgn3_1]; exact (by nlinarith : √3 * u1 / 2 - √3 / 2 + 3 * v1 / 2 < 0).ne
  · rw [sgn3_2]; exact (by linarith : v1 < 0).ne
  · rw [sgn3_3, sgn3_4]
    have hB : 0.09 < -u1 ^ 2 / 2 + u1 / 2 - v1 ^ 2 / 2 := by nlinarith
    exact mul_pos (by nlinarith) (by nlinarith [mul_lt_mul_of_pos_right hb.1 (by linarith : (0:ℝ) < -u1 ^ 2 / 2 + u1 / 2 - v1 ^ 2 / 2)])

/-! ## Assembly -/

private lemma DD_eta {a : ℂ} (ha : a ≠ 1) : DD (a / (a - 1)) = -DD a := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have h2 : 1 - a ≠ 0 := fun h => h1 (by rw [← neg_sub, h, neg_zero])
  have e : a / (a - 1) = 1 - (1 - a)⁻¹ := by field_simp; ring
  rw [e, DD_one_sub, DD_inv, DD_one_sub]; ring

private lemma a1_im : a1.im < 0 := by simp [a1]; linarith [v1_bounds.2]
private lemma a2_im : 0 < a2.im := by
  simp [a2]; have := v1_bounds; have := s3_bounds; linarith

private lemma DD_sum : DD a1 + DD a2 = √3 / 4 * Kc := by
  have s0 := S_step0; have s1 := S_step1; have s2 := S_step2; have s3 := S_step3
  have e0 : DD P0 = √3 / 2 * Kc := by
    rw [← DD_omg]; congr 1; apply Complex.ext <;> simp [P0, omg, S3]
  have e1 : DD P1 = 3 * √3 / 4 * Kc := by
    rw [← DD_zet]; congr 1; apply Complex.ext <;> simp [P1, zet, S3]
  have e2 : DD P2 = -(3 * √3 / 4 * Kc) := by
    rw [← DD_zet, ← DD_conj]; congr 1; apply Complex.ext <;> simp [P2, zet, S3]
  have e3 : DD P3 = -(√3 / 2 * Kc) := by
    rw [← DD_omg, ← DD_conj]; congr 1; apply Complex.ext <;> simp [P3, omg, S3]
  have ha1 : a1 ≠ 1 := fun h => by have := a1_im; rw [h] at this; simp at this
  have ha2 : a2 ≠ 1 := fun h => by have := a2_im; rw [h] at this; simp at this
  have x0a1 : X0 a1 = a1 / (a1 - 1) := eq_div_of_mul_eq (sub_ne_zero.mpr ha1) lX0a1
  have x0a2 : X0 a2 = a2 / (a2 - 1) := eq_div_of_mul_eq (sub_ne_zero.mpr ha2) lX0a2
  rw [x0a1, x0a2, DD_eta ha1, DD_eta ha2] at s0
  rw [lX4a1, lX4a2] at s3
  linarith

private lemma arg_omc : Complex.arg (-1/2 - S3/2 * Complex.I) = -(2 * π / 3) := by
  have hc : Real.cos (-(2 * π / 3)) = -1/2 := by
    rw [Real.cos_neg, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hs : Real.sin (-(2 * π / 3)) = -(√3 / 2) := by
    rw [Real.sin_neg, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have e : (-1/2 - S3/2 * Complex.I : ℂ)
      = Complex.cos ((-(2 * π / 3) : ℝ) : ℂ) + Complex.sin ((-(2 * π / 3) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]; simp only [S3]; push_cast; ring
  rw [e, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

private lemma theta_sum : (Complex.arg (1 - a1) - Complex.arg (-a1))
    + (Complex.arg (1 - a2) - Complex.arg (-a2)) = -(2 * π / 3) := by
  have i1 := a1_im; have i2 := a2_im
  have n1 : a1 ≠ 0 := fun h => by rw [h] at i1; simp at i1
  have n2 : a2 ≠ 0 := fun h => by rw [h] at i2; simp at i2
  have m1 : (1 - a1) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have m2 : (1 - a2) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have nn1 : -a1 ≠ 0 := neg_ne_zero.mpr n1
  have nn2 : -a2 ≠ 0 := neg_ne_zero.mpr n2
  -- bounds on the individual args
  have b1 : 0 ≤ Complex.arg (1 - a1) := Complex.arg_nonneg_iff.mpr (by simp; linarith)
  have b2 : Complex.arg (1 - a1) < π := Complex.arg_lt_pi_iff.mpr (Or.inr (by simp; linarith))
  have b3 : 0 ≤ Complex.arg (-a1) := Complex.arg_nonneg_iff.mpr (by simp; linarith)
  have b4 : Complex.arg (-a1) < π := Complex.arg_lt_pi_iff.mpr (Or.inr (by simp; linarith))
  have c1 : Complex.arg (1 - a2) < 0 := Complex.arg_neg_iff.mpr (by simp; linarith)
  have c2 := Complex.neg_pi_lt_arg (1 - a2)
  have c3 : Complex.arg (-a2) < 0 := Complex.arg_neg_iff.mpr (by simp; linarith)
  have c4 := Complex.neg_pi_lt_arg (-a2)
  -- theta1 = arg w1 < 0
  have hw1 : (Complex.arg ((1 - a1) / -a1) : Real.Angle)
      = ((Complex.arg (1 - a1) - Complex.arg (-a1) : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle m1 nn1, Real.Angle.coe_sub]
  have hw1' : Complex.arg ((1 - a1) / -a1) = Complex.arg (1 - a1) - Complex.arg (-a1) := by
    have := congrArg Real.Angle.toReal hw1
    rwa [Complex.arg_coe_angle_toReal_eq_arg,
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩] at this
  have w1im : ((1 - a1) / -a1).im < 0 := by
    rw [Complex.div_im, ← sub_div]
    apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr nn1)
    simp [a1]; nlinarith [v1_bounds.2]
  have t1 : Complex.arg (1 - a1) - Complex.arg (-a1) < 0 := by
    rw [← hw1']; exact Complex.arg_neg_iff.mpr w1im
  -- angle sum
  have hprod : (1 - a1) / -a1 * ((1 - a2) / -a2) = -1/2 - S3/2 * Complex.I := by
    have hq : a1 * a2 ≠ 0 := mul_ne_zero n1 n2
    rw [div_mul_div_comm, neg_mul_neg, div_eq_iff hq, lW]
  have hang : ((Complex.arg (1 - a1) - Complex.arg (-a1)
      + (Complex.arg (1 - a2) - Complex.arg (-a2)) : ℝ) : Real.Angle) = ((-(2 * π / 3) : ℝ) : Real.Angle) := by
    rw [← arg_omc, ← hprod, Complex.arg_mul_coe_angle (div_ne_zero m1 nn1) (div_ne_zero m2 nn2),
      Complex.arg_div_coe_angle m1 nn1, Complex.arg_div_coe_angle m2 nn2]
    simp only [Real.Angle.coe_add, Real.Angle.coe_sub]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra h; push Not at h; nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra h; push Not at h; nlinarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk1
    have h2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk; simp at hk; linarith

private lemma a_hq : a1 * a2 = -1/6 + S3/6 * Complex.I := by
  linear_combination a1 * a_hp - a_hΦ1

private lemma om9_eq (m : ℝ) :
    om9 m = 2 / √3 * ((1 / ((m : ℂ) - a1)).im + (1 / ((m : ℂ) - a2)).im) := by
  have hm1 : (m : ℂ) - a1 ≠ 0 := sub_ne_of_im a1_im.ne m
  have hm2 : (m : ℂ) - a2 ≠ 0 := sub_ne_of_im a2_im.ne' m
  set Dm : ℂ := (m : ℂ) ^ 2 + (-1/2 - S3/6 * Complex.I) * m + (-1/6 + S3/6 * Complex.I) with hDm
  have hre : Dm.re = m ^ 2 - m / 2 - 1 / 6 := by simp [hDm, S3, sq]; ring
  have him : Dm.im = √3 / 6 * (1 - m) := by simp [hDm, S3, sq]; ring
  have hD0 : Dm ≠ 0 := by
    intro h
    have h1 : Dm.im = 0 := by rw [h, Complex.zero_im]
    have h2 : Dm.re = 0 := by rw [h, Complex.zero_re]
    rw [him] at h1; rw [hre] at h2
    have : m = 1 := by
      have := s3pos
      have : 1 - m = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact h
      linarith
    rw [this] at h2; norm_num at h2
  have hns : Complex.normSq Dm = (1 - 9 * mu m) / 9 := by
    rw [Complex.normSq_apply, hre, him, mu]; linear_combination ((1 - m) ^ 2 / 36) * s3sq
  have hmu : 1 - 9 * mu m ≠ 0 := by
    have := Complex.normSq_pos.mpr hD0; rw [hns] at this; linarith
  have hsum : 1 / ((m : ℂ) - a1) + 1 / ((m : ℂ) - a2)
      = (2 * (m : ℂ) + (-1/2 - S3/6 * Complex.I)) / Dm := by
    rw [div_add_div _ _ hm1 hm2, div_eq_div_iff (mul_ne_zero hm1 hm2) hD0, hDm]
    linear_combination ((2 * (m : ℂ) + (-1/2 - S3/6 * Complex.I)) * m
      - ((m : ℂ) ^ 2 + (-1/2 - S3/6 * Complex.I) * m + (-1/6 + S3/6 * Complex.I))) * a_hp
      - (2 * (m : ℂ) + (-1/2 - S3/6 * Complex.I)) * a_hq
  have nre : (2 * (m : ℂ) + (-1/2 - S3/6 * Complex.I)).re = 2 * m - 1 / 2 := by simp [S3]; ring
  have nim : (2 * (m : ℂ) + (-1/2 - S3/6 * Complex.I)).im = -(√3 / 6) := by simp [S3]
  rw [← Complex.add_im, hsum, Complex.div_im, hns, hre, him, nre, nim, om9]
  have := s3pos
  field_simp
  ring

private lemma ii1 {a : ℂ} (ha : a.im ≠ 0) :
    IntervalIntegrable (fun m : ℝ => log m * (1 / ((m : ℂ) - a)).im) volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.mul_continuousOn (cont_im_inv ha).continuousOn

private lemma ii2 {a : ℂ} (ha : a.im ≠ 0) :
    IntervalIntegrable (fun m : ℝ => log (1 - m) * (1 / ((m : ℂ) - a)).im) volume 0 1 := by
  have hl : IntervalIntegrable (fun m : ℝ => log (1 - m)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  exact hl.mul_continuousOn (cont_im_inv ha).continuousOn

private lemma log_rel {a : ℂ} (h0 : a ≠ 0) (h1 : 1 - a ≠ 0) (h : a ^ 3 * (1 - a) = 1 / 9) :
    log ‖1 - a‖ = -2 * log 3 - 3 * log ‖a‖ := by
  have e := congrArg (fun z : ℂ => log ‖z‖) h
  simp only [norm_mul, norm_pow] at e
  rw [Real.log_mul (pow_ne_zero 3 (norm_ne_zero_iff.mpr h0)) (norm_ne_zero_iff.mpr h1),
    Real.log_pow] at e
  have h9 : ‖(1 / 9 : ℂ)‖ = 1 / 9 := by norm_num
  rw [h9, one_div, Real.log_inv, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow] at e
  push_cast at e
  linarith

/-- Piece E3. -/
theorem piece419E3 : 3 * IX0 + IM9 = 8 / (3 * √3) * (π * log 3) - 2 * Kc := by
  have ha1 : a1.im ≠ 0 := a1_im.ne
  have ha2 : a2.im ≠ 0 := a2_im.ne'
  have eX : IX0 = 2 / √3 * (∫ m in (0:ℝ)..1, log m * (1 / ((m : ℂ) - a1)).im)
      + 2 / √3 * (∫ m in (0:ℝ)..1, log m * (1 / ((m : ℂ) - a2)).im) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((ii1 ha1).const_mul _) ((ii1 ha2).const_mul _)]
    unfold IX0
    refine intervalIntegral.integral_congr (fun m _ => ?_)
    rw [om9_eq]; ring
  have eM : IM9 = 2 / √3 * (∫ m in (0:ℝ)..1, log (1 - m) * (1 / ((m : ℂ) - a1)).im)
      + 2 / √3 * (∫ m in (0:ℝ)..1, log (1 - m) * (1 / ((m : ℂ) - a2)).im) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((ii2 ha1).const_mul _) ((ii2 ha2).const_mul _)]
    unfold IM9
    refine intervalIntegral.integral_congr (fun m _ => ?_)
    rw [om9_eq]; ring
  rw [eX, eM, J1 ha1, J1 ha2, J2 ha1, J2 ha2]
  simp only [one_div, DD_inv, DD_one_sub, neg_neg]
  have n1 : a1 ≠ 0 := fun h => ha1 (by rw [h, Complex.zero_im])
  have n2 : a2 ≠ 0 := fun h => ha2 (by rw [h, Complex.zero_im])
  have m1 : (1 - a1) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; exact ha1 this
  have m2 : (1 - a2) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; exact ha2 this
  rw [log_rel n1 m1 lMu1, log_rel n2 m2 lMu2]
  have hθ := theta_sum
  have hD := DD_sum
  set t1 := Complex.arg (1 - a1) - Complex.arg (-a1)
  set t2 := Complex.arg (1 - a2) - Complex.arg (-a2)
  have key : 3 * (2 / √3 * (-DD a1 + log ‖a1‖ * t1) + 2 / √3 * (-DD a2 + log ‖a2‖ * t2))
      + (2 / √3 * (-DD a1 + (-2 * log 3 - 3 * log ‖a1‖) * t1)
        + 2 / √3 * (-DD a2 + (-2 * log 3 - 3 * log ‖a2‖) * t2))
      = 2 / √3 * (-4 * (DD a1 + DD a2) - 2 * log 3 * (t1 + t2)) := by ring
  rw [key, hD, hθ]
  have := s3pos
  field_simp
  ring

end Sun423
