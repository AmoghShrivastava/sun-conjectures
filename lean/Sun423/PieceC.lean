module

public import Mathlib.Analysis.PSeries
public import Sun423.Eq423Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Sun423
open MeasureTheory Set Real Filter Topology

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

private noncomputable def ua (t : ℝ) : ℝ := 4 * t ^ 4 / (1 + 2 * t ^ 2) ^ 2
private noncomputable def ub (t : ℝ) : ℝ := 4 * t ^ 3 / (1 + 2 * t ^ 2) ^ 2
private noncomputable def UU (t : ℝ) : ℂ := (ua t : ℂ) + (ub t : ℂ) * Complex.I

private lemma UU_norm_lt (t : ℝ) : ‖UU t‖ < 1 := by
  have hp : 0 < 1 + 2 * t ^ 2 := by positivity
  have h : ‖UU t‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, UU, Complex.normSq_add_mul_I, ua, ub, div_pow, div_pow,
      ← add_div, div_lt_one (by positivity)]
    have : ((1 + 2 * t ^ 2) ^ 2) ^ 2 - ((4 * t ^ 4) ^ 2 + (4 * t ^ 3) ^ 2)
        = 1 + 8 * t ^ 2 + 24 * t ^ 4 + 16 * t ^ 6 := by ring
    nlinarith [sq_nonneg t, pow_two_nonneg (t ^ 2), pow_two_nonneg (t ^ 3)]
  nlinarith [norm_nonneg (UU t)]

private lemma UU_re_lt (t : ℝ) : ua t < 1 := by
  have hp : 0 < 1 + 2 * t ^ 2 := by positivity
  rw [ua, div_lt_one (by positivity)]
  nlinarith [sq_nonneg t]

private lemma key_mul (t : ℝ) :
    ((1 : ℂ) + (t : ℂ) * Complex.I) * (1 - UU t) = 1 + (yA t : ℂ) * Complex.I := by
  have hp : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  apply Complex.ext <;>
  simp only [UU, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.sub_im,
    Complex.one_im, ua, ub, yA] <;> field_simp <;> ring

private lemma log_one_add_mul_I (y : ℝ) :
    Complex.log (1 + (y : ℂ) * Complex.I) = ((Real.log (1 + y ^ 2) / 2 : ℝ) : ℂ)
      + (arctan y : ℂ) * Complex.I := by
  have hn : ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ = √(1 + y ^ 2) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, Complex.norm_add_mul_I]; norm_num
  apply Complex.ext
  · rw [Complex.log_re, hn, Real.log_sqrt (by positivity)]; simp
  · rw [Complex.log_im, Complex.arg_of_re_nonneg (by simp), hn, Real.arctan_eq_arcsin]; simp

private lemma log_one_sub_UU (t : ℝ) :
    Complex.log (1 - UU t) = Complex.log (1 + (yA t : ℂ) * Complex.I)
      - Complex.log (1 + (t : ℂ) * Complex.I) := by
  have h1 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hre : 0 < (1 - UU t).re := by simp [UU]; linarith [UU_re_lt t]
  have h2 : (1 : ℂ) - UU t ≠ 0 := by intro h; rw [h] at hre; simp at hre
  rw [← key_mul, (Complex.log_mul_eq_add_log_iff h1 h2).mpr]
  · ring
  have a1 := Complex.abs_arg_le_pi_div_two_iff.mpr (show (0:ℝ) ≤ ((1 : ℂ) + (t : ℂ) * Complex.I).re by simp)
  have a2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_le] at a1; rw [abs_lt] at a2
  constructor <;> linarith [Real.pi_pos]

private noncomputable def UUd (t : ℝ) : ℂ :=
  ((16 * t ^ 3 / (1 + 2 * t ^ 2) ^ 3 : ℝ) : ℂ)
    + (((12 * t ^ 2 - 8 * t ^ 4) / (1 + 2 * t ^ 2) ^ 3 : ℝ) : ℂ) * Complex.I

private lemma ua_hasDerivAt (t : ℝ) : HasDerivAt ua (16 * t ^ 3 / (1 + 2 * t ^ 2) ^ 3) t := by
  have hp : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 2) (2 * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul 2).const_add 1
  have := ((hasDerivAt_pow 4 t).const_mul 4).div (hd.pow 2) (pow_ne_zero 2 hp)
  convert this using 1
  · funext x; simp only [ua, ub, Pi.div_apply, Pi.pow_apply]
  · simp only [Pi.pow_apply]; push_cast; field_simp; ring

private lemma ub_hasDerivAt (t : ℝ) :
    HasDerivAt ub ((12 * t ^ 2 - 8 * t ^ 4) / (1 + 2 * t ^ 2) ^ 3) t := by
  have hp : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 2) (2 * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul 2).const_add 1
  have := ((hasDerivAt_pow 3 t).const_mul 4).div (hd.pow 2) (pow_ne_zero 2 hp)
  convert this using 1
  · funext x; simp only [ua, ub, Pi.div_apply, Pi.pow_apply]
  · simp only [Pi.pow_apply]; push_cast; field_simp; ring

private lemma UU_hasDerivAt (t : ℝ) : HasDerivAt UU (UUd t) t :=
  (ua_hasDerivAt t).ofReal_comp.add ((ub_hasDerivAt t).ofReal_comp.mul_const Complex.I)

private lemma UUd_eq {t : ℝ} (ht : t ≠ 0) :
    UUd t = (((hA t / 3 : ℝ) : ℂ) + ((-1 / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I) * UU t := by
  have hp : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have hq : (1 + t ^ 2) ≠ 0 := by positivity
  apply Complex.ext <;>
  simp only [UU, UUd, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, Complex.sub_im, Complex.one_im, ua, ub, hA] <;> field_simp <;> ring

private noncomputable def dRe (t : ℝ) : ℝ :=
  hA t / 3 * (Real.log (1 + t ^ 2) / 2 - ellA t / 2) + (arctan t - thA t) / (1 + t ^ 2)

private lemma reLi2_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x => (Li2C (UU x)).re) (dRe t) t := by
  have h1 := (Li2C_hasDerivAt (UU_norm_lt t)).comp t (UU_hasDerivAt t)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  convert h2 using 1
  · funext x; rfl
  · rw [Complex.reCLM_apply, UUd_eq ht, show ∀ a b c : ℂ, a * (b * c) = b * (c * a) by intros; ring,
      mul_tsum_eq_neg_log (UU_norm_lt t), log_one_sub_UU, log_one_add_mul_I, log_one_add_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.mul_im, Complex.sub_im, Complex.neg_im, dRe, ellA, thA]
    ring

private lemma thA_hasDerivAt (t : ℝ) : HasDerivAt thA (dthA t) t := by
  have hp : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 2) (2 * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul 2).const_add 1
  have hy : HasDerivAt yA ((1 - 6 * t ^ 2) / (1 + 2 * t ^ 2) ^ 3) t := by
    have := (hasDerivAt_id t).div (hd.pow 2) (pow_ne_zero 2 hp)
    convert this using 1
    · funext x; simp only [yA, Pi.div_apply, Pi.pow_apply, id]
    · simp only [Pi.pow_apply, id]; push_cast; field_simp; ring
  have := hy.arctan
  convert this using 1
  · funext x; rfl
  · rw [dthA]; ring

private noncomputable def Phi (t : ℝ) : ℝ := -6 * (Li2C (UU t)).re - 12 * t * thA t

private lemma Phi_hasDerivAt {t : ℝ} (ht : 0 < t) : HasDerivAt Phi (GA t - 6 * KA t) t := by
  have h := ((reLi2_hasDerivAt ht.ne').const_mul (-6)).sub
    (((hasDerivAt_id t).const_mul 12).mul (thA_hasDerivAt t))
  convert h using 1
  · funext x; simp [Phi]
  · have hq : (1 + t ^ 2) ≠ 0 := by positivity
    have hp : (1 + 2 * t ^ 2) ≠ 0 := by positivity
    simp only [dRe, GA, KA, hA, id]
    field_simp
    ring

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

private lemma Li2C_one : (Li2C 1).re = π ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h
  norm_num at h
  have hc := Complex.hasSum_ofReal.mpr h
  have : Li2C 1 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
    rw [Li2C, ← hc.tsum_eq]
    congr 1; funext n; push_cast; simp
  rw [this, Complex.ofReal_re]

private lemma UU_continuous : Continuous UU :=
  continuous_iff_continuousAt.mpr fun t => (UU_hasDerivAt t).continuousAt

private lemma UU_tendsto : Tendsto UU atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hua : Tendsto ua atTop (𝓝 1) := by
    have h0 : Tendsto (fun t => 1 - ua t) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hinv
      · filter_upwards with t; linarith [UU_re_lt t]
      · filter_upwards [eventually_ge_atTop 1] with t ht
        have hp : 0 < 1 + 2 * t ^ 2 := by positivity
        rw [ua, one_sub_div (by positivity), div_le_iff₀ (by positivity)]
        rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
        nlinarith [pow_le_pow_left₀ zero_le_one ht 2, pow_le_pow_left₀ zero_le_one ht 3,
          pow_le_pow_left₀ zero_le_one ht 4]
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using this
  have hub : Tendsto ub atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv
    · filter_upwards [eventually_ge_atTop 0] with t ht; rw [ub]; positivity
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have hp : 0 < 1 + 2 * t ^ 2 := by positivity
      rw [ub, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith)]
      nlinarith [pow_le_pow_left₀ zero_le_one ht 2, pow_le_pow_left₀ zero_le_one ht 3,
        pow_le_pow_left₀ zero_le_one ht 4]
  have := ((Complex.continuous_ofReal.tendsto _).comp hua).add
    (((Complex.continuous_ofReal.tendsto _).comp hub).mul_const Complex.I)
  simp only [Function.comp_def, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero] at this
  exact this

private lemma t_thA_tendsto : Tendsto (fun t => t * thA t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have : 0 ≤ yA t := by rw [yA]; positivity
    exact mul_nonneg ht (Real.arctan_nonneg.mpr this)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hy : 0 ≤ yA t := by rw [yA]; positivity
    have h1 : t * thA t ≤ t * yA t := mul_le_mul_of_nonneg_left (Real.arctan_le_self hy) (by linarith)
    refine h1.trans ?_
    have hp : 0 < 1 + 2 * t ^ 2 := by positivity
    rw [yA, mul_div_assoc', div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith [pow_le_pow_left₀ zero_le_one ht 2, pow_le_pow_left₀ zero_le_one ht 3,
      pow_le_pow_left₀ zero_le_one ht 4]

private lemma Phi_tendsto : Tendsto Phi atTop (𝓝 (-π ^ 2)) := by
  have hmem : ∀ t, UU t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (UU_norm_lt t).le
  have h1 : Tendsto (fun t => Li2C (UU t)) atTop (𝓝 (Li2C 1)) := by
    have hc := Li2C_continuousOn 1 (by simp)
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨UU_tendsto, Eventually.of_forall hmem⟩)
  have h2 := ((Complex.continuous_re.tendsto _).comp h1).const_mul (-6) |>.sub
    (t_thA_tendsto.const_mul 12)
  rw [Function.comp_def, Li2C_one] at h2
  convert h2 using 2
  · simp only [Phi]; ring
  · ring

private lemma Phi_continuous : Continuous Phi := by
  have hmem : ∀ t, UU t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (UU_norm_lt t).le
  have h1 : Continuous fun t => Li2C (UU t) :=
    Li2C_continuousOn.comp_continuous UU_continuous hmem
  have hy : Continuous yA := by
    show Continuous fun t : ℝ => t / (1 + 2 * t ^ 2) ^ 2
    have hc : Continuous (fun t : ℝ => (1 + 2 * t ^ 2) ^ 2) := by fun_prop
    have hne : ∀ x : ℝ, (1 + 2 * x ^ 2) ^ 2 ≠ 0 := fun x => by positivity
    exact continuous_id.div hc hne
  have h2 : Continuous thA := Real.continuous_arctan.comp hy
  unfold Phi
  fun_prop

private lemma Phi_zero : Phi 0 = 0 := by
  have : UU 0 = 0 := by simp [UU, ua, ub]
  simp [Phi, this, Li2C]

/-- Piece C. -/
theorem pieceC (hG : IntegrableOn GA (Ioi 0)) (hK : IntegrableOn KA (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), GA t = -π ^ 2 + 6 * ∫ t in Ioi (0 : ℝ), KA t := by
  have hint : IntegrableOn (fun t => GA t - 6 * KA t) (Ioi 0) := hG.sub (hK.const_mul 6)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto Phi_continuous.continuousWithinAt
    (fun x hx => Phi_hasDerivAt (mem_Ioi.mp hx)) hint Phi_tendsto
  rw [integral_sub hG (hK.const_mul 6), integral_const_mul, Phi_zero] at h
  linarith

end Sun423
