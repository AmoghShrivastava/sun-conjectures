module

public import Mathlib.Analysis.PSeries
public import Sun423.Eq48Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Sun423
open MeasureTheory Set Real Filter Topology

private lemma Li2R_hasDerivAt_aux {x : ℝ} (hx : |x| < 1) :
    HasDerivAt Li2R (∑' n : ℕ, x ^ n / ((n : ℝ) + 1)) x := by
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hzr : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hr]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => r ^ n)
    (g := fun n w => w ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (g' := fun n w => w ^ n / ((n : ℝ) + 1))
    (summable_geometric_of_lt_one hr0 hr1) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    ?_ ?_ (Metric.mem_ball_self (by linarith [abs_nonneg x])) ?_ hzr
  · intro n w _
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have := ((hasDerivAt_pow (n + 1) w).div_const (((n : ℝ) + 1) ^ 2))
    convert this using 1
    push_cast
    field_simp
  · intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_div, norm_pow]
    have h1 : (1 : ℝ) ≤ ‖(n : ℝ) + 1‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    calc ‖w‖ ^ n / ‖(n : ℝ) + 1‖ ≤ ‖w‖ ^ n / 1 := by
          apply div_le_div_of_nonneg_left (by positivity) one_pos h1
      _ ≤ r ^ n := by rw [div_one]; exact pow_le_pow_left₀ (norm_nonneg _) hw.le n
  · have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa using this
    simp

private lemma mul_tsum_eq_neg_log' {x : ℝ} (hx : |x| < 1) :
    x * ∑' n : ℕ, x ^ n / ((n : ℝ) + 1) = -log (1 - x) := by
  have h := hasSum_pow_div_log_of_abs_lt_one hx
  have h2 : HasSum (fun n : ℕ => x * (x ^ n / ((n : ℝ) + 1))) (-log (1 - x)) := by
    convert h using 2 with n; ring
  rw [← h2.tsum_eq, tsum_mul_left]

private lemma Li2R_hasDerivAt {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt Li2R (-log (1 - x) / x) x := by
  convert Li2R_hasDerivAt_aux hx using 1
  rw [← mul_tsum_eq_neg_log' hx]; field_simp

private lemma Li2R_continuousOn : ContinuousOn Li2R (Icc (-1) 1) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (fun n => ?_) hs ?_
  · exact ((continuous_pow (n + 1)).div_const _).continuousOn
  · intro n z hz
    have hz' : |z| ≤ 1 := abs_le.mpr ⟨hz.1, hz.2⟩
    rw [norm_div, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < (n:ℝ) + 1)]
    gcongr
    exact pow_le_one₀ (abs_nonneg _) hz'

private lemma Li2R_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt Li2R x := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  exact Li2R_continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma Li2R_one : Li2R 1 = π ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h
  norm_num at h
  rw [Li2R, ← h.tsum_eq]
  congr 1; funext n; simp

private lemma Li2R_zero : Li2R 0 = 0 := by simp [Li2R]

private lemma tendsto_log_mul_log :
    Tendsto (fun u => log u * log (1 - u)) (𝓝 0) (𝓝 0) := by
  have hc : Tendsto (fun u : ℝ => 2 * |u * log u|) (𝓝 0) (𝓝 0) := by
    have := (continuous_mul_log.tendsto 0)
    simp only [zero_mul] at this
    simpa using (this.abs).const_mul 2
  refine squeeze_zero_norm' ?_ hc
  have hev : ∀ᶠ u in 𝓝 (0:ℝ), |u| < 1 / 2 :=
    (continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with u hu
  have h1 := abs_log_sub_add_sum_range_le (x := u) (by linarith) 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one] at h1
  rw [Real.norm_eq_abs, abs_mul]
  have h2 : |log (1 - u)| ≤ 2 * |u| := by
    refine le_trans h1 ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg u]
  calc |log u| * |log (1 - u)| ≤ |log u| * (2 * |u|) := by gcongr
    _ = 2 * |u * log u| := by rw [abs_mul]; ring

private lemma ll_continuousAt {u : ℝ} (hu : u < 1) :
    ContinuousAt (fun u => log u * log (1 - u)) u := by
  rcases eq_or_ne u 0 with rfl | h
  · simpa [ContinuousAt] using tendsto_log_mul_log
  · exact (continuousAt_log h).mul
      ((continuousAt_const.sub continuousAt_id).log (sub_ne_zero.mpr (ne_of_gt hu)))

/-- Rogers' function. -/
private noncomputable def RL (x : ℝ) : ℝ := Li2R x + log x * log (1 - x) / 2

private noncomputable def RLd (u : ℝ) : ℝ := -(log (1 - u) / u + log u / (1 - u)) / 2

private lemma RL_zero : RL 0 = 0 := by simp [RL, Li2R_zero]

private lemma RL_continuousAt {u : ℝ} (h0 : -1 < u) (h1 : u < 1) : ContinuousAt RL u :=
  (Li2R_continuousAt (abs_lt.mpr ⟨h0, h1⟩)).add ((ll_continuousAt h1).div_const 2)

private lemma RL_hasDerivAt {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : HasDerivAt RL (RLd u) u := by
  have hu : u ≠ 0 := h0.ne'
  have hu' : 1 - u ≠ 0 := by linarith
  have hL := Li2R_hasDerivAt (abs_lt.mpr ⟨by linarith, h1⟩) hu
  have hl := ((hasDerivAt_id' u).const_sub 1).log hu'
  have := hL.add (((hasDerivAt_log hu).mul hl).div_const 2)
  unfold RL RLd
  convert this using 1
  field_simp
  ring

private lemma eq_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hc hd
  have hne : b - a ≠ 0 := by linarith
  have h0 : (0:ℝ) = (f b - f a) / (b - a) := hc'
  rw [eq_div_iff hne, zero_mul] at h0
  linarith

private lemma RL_reflect {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : RL x + RL (1 - x) = π ^ 2 / 6 := by
  have hc : ContinuousOn (fun t => Li2R t + Li2R (1 - t) + log t * log (1 - t)) (Icc 0 x) := by
    intro t ht
    have ht1 : t < 1 := by linarith [ht.2]
    have hA : ContinuousWithinAt Li2R (Icc 0 x) t :=
      (Li2R_continuousAt (abs_lt.mpr ⟨by linarith [ht.1], ht1⟩)).continuousWithinAt
    have hB : ContinuousWithinAt (fun t => Li2R (1 - t)) (Icc 0 x) t := by
      have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 x) (Icc (-1) 1) := by
        intro s hs; constructor <;> linarith [hs.1, hs.2]
      exact (Li2R_continuousOn.comp (continuousOn_const.sub continuousOn_id) hm) t ht
    exact (hA.add hB).add (ll_continuousAt ht1).continuousWithinAt
  have hd : ∀ t ∈ Ioo 0 x,
      HasDerivAt (fun t => Li2R t + Li2R (1 - t) + log t * log (1 - t)) 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hu : t ≠ 0 := ht0.ne'
    have hu' : 1 - t ≠ 0 := by linarith
    have hA := Li2R_hasDerivAt (abs_lt.mpr ⟨by linarith, ht1⟩) hu
    have hB : HasDerivAt (fun t => Li2R (1 - t)) _ t :=
      (Li2R_hasDerivAt (x := 1 - t) (abs_lt.mpr ⟨by linarith, by linarith⟩) hu').comp t
        ((hasDerivAt_id' t).const_sub 1)
    have hl := ((hasDerivAt_id' t).const_sub 1).log hu'
    have key : HasDerivAt (fun t => Li2R t + Li2R (1 - t) + log t * log (1 - t)) _ t :=
      (hA.add hB).add ((hasDerivAt_log hu).mul hl)
    convert key using 1
    rw [sub_sub_cancel]
    field_simp
    ring
  have h := eq_of_deriv_zero h0 hc hd
  simp only [sub_zero, Li2R_zero, Li2R_one, log_zero, zero_mul, add_zero, zero_add] at h
  rw [RL, RL, sub_sub_cancel, ← h]
  ring

private lemma RL_half : RL (1 / 2) = π ^ 2 / 12 := by
  have h := RL_reflect (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

private lemma ll'_continuousAt {u : ℝ} (hu : -1 < u) :
    ContinuousAt (fun u => log u * log (1 + u)) u := by
  have he : (fun u : ℝ => log u * log (1 + u)) = (fun u => log u * log (1 - u)) ∘ (fun u => -u) := by
    funext u; simp [Real.log_neg_eq_log, sub_neg_eq_add]
  rw [he]
  exact (ll_continuousAt (by linarith)).comp continuousAt_neg

private lemma landen {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    Li2R (-y) = -RL (y / (1 + y)) - log y * log (1 + y) / 2 := by
  have hc : ContinuousOn (fun t => Li2R (-t) + RL (t / (1 + t)) + log t * log (1 + t) / 2)
      (Icc 0 y) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hp : 0 < 1 + t := by linarith
    have hp' : 1 + t ≠ 0 := hp.ne'
    have hA : ContinuousAt (fun t => Li2R (-t)) t :=
      (Li2R_continuousAt (x := -t) (abs_lt.mpr ⟨by linarith, by linarith⟩)).comp continuousAt_neg
    have hq : t / (1 + t) < 1 := by rw [div_lt_one hp]; linarith
    have hq0 : 0 ≤ t / (1 + t) := div_nonneg ht0 hp.le
    have hi : ContinuousAt (fun t : ℝ => t / (1 + t)) t := by fun_prop (disch := assumption)
    have hB : ContinuousAt (fun t => RL (t / (1 + t))) t :=
      ContinuousAt.comp (g := RL) (RL_continuousAt (by linarith) hq) hi
    exact ((hA.add hB).add ((ll'_continuousAt (by linarith)).div_const 2)).continuousWithinAt
  have hd : ∀ t ∈ Ioo 0 y,
      HasDerivAt (fun t => Li2R (-t) + RL (t / (1 + t)) + log t * log (1 + t) / 2) 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hu : t ≠ 0 := ht0.ne'
    have hp : 0 < 1 + t := by linarith
    have hA : HasDerivAt (fun t => Li2R (-t)) _ t :=
      (Li2R_hasDerivAt (x := -t) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      (neg_ne_zero.mpr hu)).comp t (hasDerivAt_neg t)
    have hq : t / (1 + t) < 1 := by rw [div_lt_one hp]; linarith
    have hq0 : 0 < t / (1 + t) := div_pos ht0 hp
    have hg : HasDerivAt (fun t => t / (1 + t)) (1 / (1 + t) ^ 2) t := by
      have := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) hp.ne'
      convert this using 1; field_simp; ring
    have hB : HasDerivAt (fun t => RL (t / (1 + t))) _ t := HasDerivAt.comp (h₂ := RL) t (RL_hasDerivAt hq0 hq) hg
    have hl := ((hasDerivAt_id' t).const_add 1).log hp.ne'
    have key : HasDerivAt (fun t => Li2R (-t) + RL (t / (1 + t)) + log t * log (1 + t) / 2) _ t :=
      (hA.add hB).add (((hasDerivAt_log hu).mul hl).div_const 2)
    convert key using 1
    have e1 : log (t / (1 + t)) = log t - log (1 + t) := Real.log_div hu hp.ne'
    have e2 : log (1 - t / (1 + t)) = -log (1 + t) := by
      rw [show 1 - t / (1 + t) = (1 + t)⁻¹ by field_simp; ring, Real.log_inv]
    simp only [RLd, e1, e2, sub_neg_eq_add]
    field_simp
    ring
  have h := eq_of_deriv_zero h0 hc hd
  simp only [neg_zero, Li2R_zero, zero_div, RL_zero, log_zero, zero_mul, add_zero] at h
  linarith

private lemma five_term {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    RL x + RL y = RL (x * y) + RL (x * (1 - y) / (1 - x * y)) + RL (y * (1 - x) / (1 - x * y)) := by
  have hc : ContinuousOn (fun t => RL t + RL y - RL (t * y) - RL (t * (1 - y) / (1 - t * y))
      - RL (y * (1 - t) / (1 - t * y))) (Icc 0 x) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hty : t * y ≤ t := by nlinarith
    have hty0 : 0 ≤ t * y := by positivity
    have hd : 0 < 1 - t * y := by linarith
    have hd' : 1 - t * y ≠ 0 := hd.ne'
    have hg2 : t * (1 - y) / (1 - t * y) < 1 := by rw [div_lt_one hd]; linarith
    have hg2' : 0 ≤ t * (1 - y) / (1 - t * y) := div_nonneg (by nlinarith) hd.le
    have hg3 : y * (1 - t) / (1 - t * y) < 1 := by rw [div_lt_one hd]; nlinarith
    have hg3' : 0 ≤ y * (1 - t) / (1 - t * y) := div_nonneg (by nlinarith) hd.le
    have i2 : ContinuousAt (fun t : ℝ => t * y) t := by fun_prop
    have i3 : ContinuousAt (fun t : ℝ => t * (1 - y) / (1 - t * y)) t := by
      fun_prop (disch := assumption)
    have i4 : ContinuousAt (fun t : ℝ => y * (1 - t) / (1 - t * y)) t := by
      fun_prop (disch := assumption)
    have c1 : ContinuousAt RL t := RL_continuousAt (by linarith) ht1
    have c2 : ContinuousAt (fun t => RL (t * y)) t :=
      ContinuousAt.comp (g := RL) (RL_continuousAt (by linarith) (by linarith)) i2
    have c3 : ContinuousAt (fun t => RL (t * (1 - y) / (1 - t * y))) t :=
      ContinuousAt.comp (g := RL) (RL_continuousAt (by linarith) hg2) i3
    have c4 : ContinuousAt (fun t => RL (y * (1 - t) / (1 - t * y))) t :=
      ContinuousAt.comp (g := RL) (RL_continuousAt (by linarith) hg3) i4
    exact ((((c1.add continuousAt_const).sub c2).sub c3).sub c4).continuousWithinAt
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => RL t + RL y - RL (t * y)
      - RL (t * (1 - y) / (1 - t * y)) - RL (y * (1 - t) / (1 - t * y))) 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hty : t * y < t := by nlinarith
    have hty0 : 0 < t * y := by positivity
    have hd : 0 < 1 - t * y := by linarith
    have hg2 : t * (1 - y) / (1 - t * y) < 1 := by rw [div_lt_one hd]; linarith
    have hg2' : 0 < t * (1 - y) / (1 - t * y) := div_pos (by nlinarith) hd
    have hg3 : y * (1 - t) / (1 - t * y) < 1 := by rw [div_lt_one hd]; nlinarith
    have hg3' : 0 < y * (1 - t) / (1 - t * y) := div_pos (by nlinarith) hd
    have d1 := RL_hasDerivAt ht0 ht1
    have d2 : HasDerivAt (fun t => RL (t * y)) _ t :=
      HasDerivAt.comp (h₂ := RL) t (RL_hasDerivAt hty0 (by linarith))
        ((hasDerivAt_id' t).mul_const y)
    have k3 : HasDerivAt (fun t => t * (1 - y) / (1 - t * y)) ((1 - y) / (1 - t * y) ^ 2) t := by
      have := ((hasDerivAt_id' t).mul_const (1 - y)).div
        (((hasDerivAt_id' t).mul_const y).const_sub 1) hd.ne'
      convert this using 1; field_simp; ring
    have k4 : HasDerivAt (fun t => y * (1 - t) / (1 - t * y)) (-(y * (1 - y)) / (1 - t * y) ^ 2) t := by
      have := (((hasDerivAt_id' t).const_sub 1).const_mul y).div
        (((hasDerivAt_id' t).mul_const y).const_sub 1) hd.ne'
      convert this using 1; field_simp; ring
    have d3 : HasDerivAt (fun t => RL (t * (1 - y) / (1 - t * y))) _ t :=
      HasDerivAt.comp (h₂ := RL) t (RL_hasDerivAt hg2' hg2) k3
    have d4 : HasDerivAt (fun t => RL (y * (1 - t) / (1 - t * y))) _ t :=
      HasDerivAt.comp (h₂ := RL) t (RL_hasDerivAt hg3' hg3) k4
    have key : HasDerivAt (fun t => RL t + RL y - RL (t * y)
        - RL (t * (1 - y) / (1 - t * y)) - RL (y * (1 - t) / (1 - t * y))) _ t :=
      (((d1.add_const (RL y)).sub d2).sub d3).sub d4
    convert key using 1
    have hy' : 1 - y ≠ 0 := by linarith
    have ht' : 1 - t ≠ 0 := by linarith
    have hd' : 1 - t * y ≠ 0 := hd.ne'
    have hd'' : 1 - y * t ≠ 0 := by rw [mul_comm]; exact hd'
    have ht0' : t ≠ 0 := ht0.ne'
    have hy0' : y ≠ 0 := hy0.ne'
    have e1 : log (t * y) = log t + log y := Real.log_mul ht0.ne' hy0.ne'
    have e2 : log (t * (1 - y) / (1 - t * y)) = log t + log (1 - y) - log (1 - t * y) := by
      rw [Real.log_div (by positivity) hd.ne', Real.log_mul ht0.ne' hy']
    have e3 : log (y * (1 - t) / (1 - t * y)) = log y + log (1 - t) - log (1 - t * y) := by
      rw [Real.log_div (by positivity) hd.ne', Real.log_mul hy0.ne' ht']
    have e4 : log (1 - t * (1 - y) / (1 - t * y)) = log (1 - t) - log (1 - t * y) := by
      rw [show 1 - t * (1 - y) / (1 - t * y) = (1 - t) / (1 - t * y) by field_simp; ring,
        Real.log_div ht' hd.ne']
    have e5 : log (1 - y * (1 - t) / (1 - t * y)) = log (1 - y) - log (1 - t * y) := by
      rw [show 1 - y * (1 - t) / (1 - t * y) = (1 - y) / (1 - t * y) by field_simp; ring,
        Real.log_div hy' hd.ne']
    have c4 : 1 - t * (1 - y) / (1 - t * y) = (1 - t) / (1 - t * y) := by field_simp; ring
    have c5 : 1 - y * (1 - t) / (1 - t * y) = (1 - y) / (1 - t * y) := by field_simp; ring
    simp only [RLd, e1, e2, e3, e4, e5]
    rw [c4, c5]
    field_simp
    ring
  have h := eq_of_deriv_zero hx0 hc hd
  simp only [zero_mul, sub_zero, mul_one, div_one, RL_zero] at h
  linarith

private lemma five_inst {x y a b c : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (ha : x * y = a) (hb : x * (1 - y) = b * (1 - x * y)) (hc : y * (1 - x) = c * (1 - x * y)) :
    RL x + RL y = RL a + RL b + RL c := by
  have hd : 1 - x * y ≠ 0 := by nlinarith
  have h := five_term hx0 hx1 hy0 hy1
  rwa [show x * (1 - y) / (1 - x * y) = b by rw [div_eq_iff hd]; exact hb,
    show y * (1 - x) / (1 - x * y) = c by rw [div_eq_iff hd]; exact hc, ha] at h

/-- Piece 48C (the dilogarithm identity). -/
theorem piece48C (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) (hν : ν ^ 3 + ν ^ 2 + ν = 1) :
    Q48 ν = -(π ^ 2 / 6) := by
  have p2 : 0 < ν ^ 2 := by positivity
  have p3 : 0 < ν ^ 3 := by positivity
  have p4 : 0 < ν ^ 4 := by positivity
  have q2 : ν ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have q3 : ν ^ 3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have q4 : ν ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hp : (1 + ν) ≠ 0 := by linarith
  have hb1 : log (1 - ν) = 2 * log ν + log (1 + ν) := by
    rw [show 1 - ν = ν ^ 2 * (1 + ν) by linear_combination (-1) * hν,
      Real.log_mul p2.ne' hp, Real.log_pow]; push_cast; ring
  have hb2 : log (1 + ν ^ 2) = log ν + 2 * log (1 + ν) := by
    rw [show 1 + ν ^ 2 = ν * (1 + ν) ^ 2 by linear_combination (-1) * hν,
      Real.log_mul h0.ne' (pow_ne_zero 2 hp), Real.log_pow]; push_cast; ring
  have hb4 : log (1 + ν ^ 4) = 2 * log ν + 3 * log (1 + ν) := by
    rw [show 1 + ν ^ 4 = ν ^ 2 * (1 + ν) ^ 3 by linear_combination (-ν ^ 2 - ν - 1) * hν,
      Real.log_mul p2.ne' (pow_ne_zero 3 hp), Real.log_pow, Real.log_pow]; push_cast; ring
  have hn2 : log (ν ^ 2) = 2 * log ν := by rw [Real.log_pow]; push_cast; ring
  have hn4 : log (ν ^ 4) = 4 * log ν := by rw [Real.log_pow]; push_cast; ring
  have hd0 : Li2R ν = RL ν - log ν * (2 * log ν + log (1 + ν)) / 2 := by
    rw [RL, hb1]; ring
  have hl1 := landen h0 h1
  rw [show ν / (1 + ν) = (1 - ν ^ 2) / 2 by
    rw [div_eq_iff hp]; linear_combination (1 / 2) * hν] at hl1
  have hl2 := landen p2 q2
  rw [show ν ^ 2 / (1 + ν ^ 2) = (1 - ν) / 2 by
    rw [div_eq_iff (by positivity)]; linear_combination (1 / 2) * hν, hn2, hb2] at hl2
  have hl4 := landen p4 q4
  rw [show ν ^ 4 / (1 + ν ^ 4) = ν ^ 3 / 2 by
    rw [div_eq_iff (by positivity)]; linear_combination (-ν ^ 4 / 2 + ν ^ 3 / 2) * hν,
    hn4, hb4] at hl4
  have r1 := five_inst (x := (1 - ν) / 2) (y := (1 - ν ^ 2) / 2) (a := ν ^ 3 / 2) (b := ν ^ 3)
    (c := ν ^ 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linear_combination (-1 / 4) * hν)
    (by linear_combination (ν ^ 3 / 4 - ν ^ 2 / 2 - 1 / 4) * hν)
    (by linear_combination (ν ^ 2 / 4 - ν / 2 - 1 / 4) * hν)
  have r2 := five_inst (x := ν ^ 2) (y := ν ^ 2) (a := ν ^ 4) (b := (1 - ν) / 2)
    (c := (1 - ν) / 2) p2 q2 p2 q2
    (by ring)
    (by linear_combination (1 / 2 - ν ^ 2 / 2) * hν)
    (by linear_combination (1 / 2 - ν ^ 2 / 2) * hν)
  have r3 := five_inst (x := (1 - ν ^ 2) / 2) (y := 1 - ν) (a := ν ^ 3) (b := (1 - ν) / 2)
    (c := (1 - ν ^ 2) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linear_combination (-1 / 2) * hν)
    (by linear_combination (1 / 4 - ν / 4) * hν)
    (by linear_combination (-ν ^ 2 / 4 + ν / 2 - 1 / 4) * hν)
  have r4 := five_inst (x := 1 / 2) (y := ν ^ 3) (a := ν ^ 3 / 2) (b := 1 - ν)
    (c := ν ^ 4) (by norm_num) (by norm_num) p3 q3
    (by ring)
    (by linear_combination (1 / 2 - ν / 2) * hν)
    (by linear_combination (ν ^ 4 / 2 - ν ^ 3 / 2) * hν)
  have r5 := five_inst (x := ν) (y := ν ^ 2) (a := ν ^ 3) (b := 1 - ν)
    (c := ν ^ 3) h0 h1 p2 q2
    (by ring)
    (by linear_combination (1 - ν) * hν)
    (by linear_combination (ν ^ 3 - ν ^ 2) * hν)
  have hr := RL_reflect h0 h1
  have hh := RL_half
  unfold Q48
  linear_combination 10 * hd0 + 14 * hl1 + 6 * hl2 - 4 * hl4 - 14 * r1 - 10 * r2 + 12 * r3
    + 10 * r4 + 6 * r5 + 4 * hr - 10 * hh

end Sun423
