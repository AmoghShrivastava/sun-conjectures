module

public import Sun423.Eq48Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace Sun423
open MeasureTheory Set Real Filter Topology

/-! ### Dilogarithm facts -/

private noncomputable def DL (y : ℝ) : ℝ := ∑' n : ℕ, y ^ n / ((n : ℝ) + 1)

private lemma li2_hasDerivAt {y : ℝ} (hy : |y| < 1) : HasDerivAt Li2R (DL y) y := by
  obtain ⟨r, hyr, hr1⟩ := exists_between hy
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg y) hyr
  have hyI : y ∈ Ioo (-r) r := ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hyr⟩
  have key := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => r ^ n) (t := Ioo (-r) r)
    (g := fun (n : ℕ) (z : ℝ) => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (z : ℝ) => z ^ n / ((n : ℝ) + 1)) (y₀ := 0)
    (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ hyI
  · exact key
  · intro n z _
    have := (hasDerivAt_pow (n + 1) z).div_const (((n : ℝ) + 1) ^ 2)
    convert this using 1
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro n z hz
    have hz' : |z| ≤ r := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < n + 1)]
    rw [div_le_iff₀ (by positivity)]
    calc |z| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg z) hz' n
      _ = r ^ n * 1 := by ring
      _ ≤ r ^ n * ((n : ℝ) + 1) := by gcongr
  · exact ⟨by linarith, hr0⟩
  · simp

private lemma DL_eq {y : ℝ} (hy : |y| < 1) (h0 : y ≠ 0) : DL y = -log (1 - y) / y := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hy).div_const y
  have h' : HasSum (fun n : ℕ => y ^ n / ((n : ℝ) + 1)) (-log (1 - y) / y) := by
    convert h using 1
    funext n
    field_simp
    ring
  exact h'.tsum_eq

private lemma li2_zero : Li2R 0 = 0 := by simp [Li2R]

private lemma li2_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) (fun n => ?_)
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have := n.cast_nonneg (α := ℝ); nlinarith
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < ((n:ℝ) + 1) ^ 2)]
  rw [div_le_iff₀ (by positivity)]
  calc |x| ^ (n + 1) = |x| ^ n * |x| := pow_succ _ _
    _ ≤ |x| ^ n * 1 := by gcongr
    _ ≤ |x| ^ n * ((n : ℝ) + 1) ^ 2 := by gcongr

private lemma li2_dup {x : ℝ} (hx : |x| < 1) : Li2R (x ^ 2) = 2 * Li2R x + 2 * Li2R (-x) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg x]
  have hxn : |-x| < 1 := by rwa [abs_neg]
  have h := (li2_summable hx).hasSum.add (li2_summable hxn).hasSum
  have he : HasSum (fun k : ℕ => (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2
      + (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (2 * k)) 0 := by
    convert hasSum_zero using 1
    funext k
    simp only
    rw [Odd.neg_pow ⟨k, rfl⟩]
    ring
  have ho : HasSum (fun k : ℕ => (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2
      + (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (2 * k + 1)) (Li2R (x ^ 2) / 2) := by
    have := (li2_summable hx2).hasSum.div_const 2
    convert this using 1
    · funext k
      simp only
      rw [Even.neg_pow ⟨k + 1, by ring⟩]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      rw [← pow_mul]
      field_simp
      ring_nf
    · rfl
  have h3 := (HasSum.even_add_odd (f := fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2
      + (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) he ho).unique h
  have e1 : Li2R x = ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := rfl
  have e2 : Li2R (-x) = ∑' n : ℕ, (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := rfl
  rw [e1, e2]
  linarith

/-! ### Monotone convergence on an interval -/

private lemma hasSum_integral_mono {b : ℝ} (hb : 0 ≤ b) (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hφ : ∀ n, ∀ t ∈ Ioo 0 b, 0 ≤ φ n t) (hint : ∀ n, IntervalIntegrable (φ n) volume 0 b)
    (hf : IntervalIntegrable f volume 0 b) (hs : ∀ t ∈ Ioo 0 b, HasSum (fun n => φ n t) (f t)) :
    HasSum (fun n => ∫ t in (0:ℝ)..b, φ n t) (∫ t in (0:ℝ)..b, f t) := by
  simp only [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  have hint' : ∀ n, IntegrableOn (φ n) (Ioo 0 b) volume := fun n =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (hint n)).mono_set Ioo_subset_Ioc_self
  have hf' : IntegrableOn f (Ioo 0 b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hf).mono_set Ioo_subset_Ioc_self
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioo (hφ n))]
  have e : ∀ n, ∑ i ∈ Finset.range n, ∫ t in Ioo 0 b, φ i t
      = ∫ t in Ioo 0 b, ∑ i ∈ Finset.range n, φ i t := fun n =>
    (integral_finsetSum _ (fun i _ => hint' i)).symm
  simp_rw [e]
  refine integral_tendsto_of_tendsto_of_monotone (μ := volume.restrict (Ioo 0 b))
    (f := fun n t => ∑ i ∈ Finset.range n, φ i t) (F := f)
    (fun n => integrable_finsetSum _ (fun i _ => hint' i)) hf' ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine monotone_nat_of_le_succ (fun n => ?_)
    rw [Finset.sum_range_succ]
    linarith [hφ n t ht]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hs t ht).tendsto_sum_nat

/-! ### The parametrisation -/

private noncomputable def tp (g : ℝ) : ℝ := 4 * (1 - 3 * g ^ 2) / (1 + g ^ 2) ^ 3

private lemma tauC_hasDerivAt (g : ℝ) : HasDerivAt tauC (tp g) g := by
  have hD : (1 + g ^ 2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ 2) (2 * (1 + g ^ 2) * (2 * g)) g := by
    have := ((hasDerivAt_pow 2 g).const_add (1:ℝ)).pow 2
    convert this using 1
    norm_num
  have h2 : HasDerivAt (fun s : ℝ => 4 * s) 4 g := by
    simpa using (hasDerivAt_id g).const_mul (4:ℝ)
  have := h2.div h1 (pow_ne_zero 2 hD)
  unfold tauC tp
  convert this using 1
  field_simp
  ring

private lemma tauC_cont : Continuous tauC := by
  show Continuous (fun g : ℝ => 4 * g / (1 + g ^ 2) ^ 2)
  have hc : ∀ g : ℝ, (1 + g ^ 2) ^ 2 ≠ 0 := fun g => by positivity
  have hn : Continuous (fun g : ℝ => 4 * g) := by fun_prop
  have hd : Continuous (fun g : ℝ => (1 + g ^ 2) ^ 2) := by fun_prop
  exact hn.div hd hc

private lemma tp_cont : Continuous tp := by
  show Continuous (fun g : ℝ => 4 * (1 - 3 * g ^ 2) / (1 + g ^ 2) ^ 3)
  have hc : ∀ g : ℝ, (1 + g ^ 2) ^ 3 ≠ 0 := fun g => by positivity
  have hn : Continuous (fun g : ℝ => 4 * (1 - 3 * g ^ 2)) := by fun_prop
  have hd : Continuous (fun g : ℝ => (1 + g ^ 2) ^ 3) := by fun_prop
  exact hn.div hd hc

private lemma tau_pos {g : ℝ} (hg0 : 0 < g) : 0 < tauC g := by unfold tauC; positivity

private lemma tauC_zero : tauC 0 = 0 := by simp [tauC]

section nu
variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hν : ν ^ 3 + ν ^ 2 + ν = 1)
include h0 h1 hν

private lemma nu_sq_lt : ν ^ 2 < 1 / 3 := by nlinarith

omit h0 h1 in
private lemma nu4 : 1 + ν ^ 4 = 2 * ν := by linear_combination (ν - 1) * hν

private lemma tau_g0 : tauC (ν ^ 2) = 1 := by
  have h := nu4 hν
  unfold tauC
  rw [show 1 + (ν ^ 2) ^ 2 = 2 * ν by rw [← h]; ring]
  field_simp
  ring

omit h0 h1 in
private lemma cubic_g0 : (ν ^ 2) ^ 3 + (ν ^ 2) ^ 2 + 3 * ν ^ 2 = 1 := by
  linear_combination (ν ^ 3 - ν ^ 2 + ν + 1) * hν

private lemma cubic_le {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ ν ^ 2) : g ^ 3 + g ^ 2 + 3 * g ≤ 1 := by
  have a2 := pow_le_pow_left₀ hg0 hg 2
  have a3 := pow_le_pow_left₀ hg0 hg 3
  linarith [cubic_g0 hν]

private lemma cubic_lt {g : ℝ} (hg0 : 0 ≤ g) (hg : g < ν ^ 2) : g ^ 3 + g ^ 2 + 3 * g < 1 := by
  have a2 := pow_lt_pow_left₀ hg hg0 (two_ne_zero)
  have a3 := pow_lt_pow_left₀ hg hg0 (by norm_num : (3:ℕ) ≠ 0)
  linarith [cubic_g0 hν]

private lemma g_bounds {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ ν ^ 2) : g < 1 / 3 ∧ 0 < 1 - 3 * g ^ 2 := by
  have := nu_sq_lt h0 h1 hν
  constructor <;> nlinarith

private lemma tau_lt_one {g : ℝ} (hg0 : 0 ≤ g) (hg : g < ν ^ 2) : tauC g < 1 := by
  have hc := cubic_lt h0 h1 hν hg0 hg
  have hb := (g_bounds h0 h1 hν hg0 hg.le).1
  unfold tauC
  rw [div_lt_one (by positivity)]
  have := mul_pos (by linarith : (0:ℝ) < 1 - g) (by linarith : (0:ℝ) < 1 - (g ^ 3 + g ^ 2 + 3 * g))
  nlinarith [this]

private lemma tp_pos {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ ν ^ 2) : 0 < tp g := by
  have := (g_bounds h0 h1 hν hg0 hg).2
  unfold tp; positivity

end nu

private noncomputable def eF (m : ℕ) (g : ℝ) : ℝ := tauC g ^ m * (-log (tauC g)) * tp g

private noncomputable def Aint (m : ℕ) (u : ℝ) : ℝ :=
  u ^ m * (u * log u) * (-(1 / ((m : ℝ) + 1))) + u ^ (m + 1) / ((m : ℝ) + 1) ^ 2

private lemma Aint_cont (m : ℕ) : Continuous (Aint m) := by
  unfold Aint
  have := Real.continuous_mul_log
  fun_prop

private lemma Aint_hasDerivAt (m : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (Aint m) (-(u ^ m * log u)) u := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * u ^ m) u := by
    simpa using hasDerivAt_pow (m + 1) u
  have h2 := (h1.mul (Real.hasDerivAt_log hu.ne')).mul_const (-(1 / ((m : ℝ) + 1)))
  have h3 := h1.div_const (((m : ℝ) + 1) ^ 2)
  have h4 := h2.add h3
  unfold Aint
  refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with s
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · push_cast
    field_simp
    ring

section nu2
variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hν : ν ^ 3 + ν ^ 2 + ν = 1)
include h0 h1 hν

private lemma eF_nonneg (m : ℕ) {g : ℝ} (hg : g ∈ Ioo 0 (ν ^ 2)) : 0 ≤ eF m g := by
  have ht := tau_pos hg.1
  have ht1 := tau_lt_one h0 h1 hν hg.1.le hg.2
  have hp := tp_pos h0 h1 hν hg.1.le hg.2.le
  unfold eF
  have : 0 ≤ -log (tauC g) := by
    have := Real.log_nonpos ht.le ht1.le
    linarith
  positivity

private lemma eF_integral (m : ℕ) :
    IntervalIntegrable (eF m) volume 0 (ν ^ 2) ∧ ∫ g in (0:ℝ)..ν ^ 2, eF m g = 1 / ((m : ℝ) + 1) ^ 2 := by
  have hcont : ContinuousOn (fun g => Aint m (tauC g)) (Icc 0 (ν ^ 2)) :=
    ((Aint_cont m).comp tauC_cont).continuousOn
  have hderiv : ∀ x ∈ Ioo 0 (ν ^ 2), HasDerivAt (fun g => Aint m (tauC g)) (eF m x) x := by
    intro x hx
    have := (Aint_hasDerivAt m (tau_pos hx.1)).comp x (tauC_hasDerivAt x)
    exact this.congr_deriv (by unfold eF; ring)
  have hint : IntervalIntegrable (eF m) volume 0 (ν ^ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv (fun x hx => eF_nonneg h0 h1 hν m hx))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hcont hderiv hint]
  simp [tau_g0 h0 h1 hν, tauC_zero, Aint]

private lemma tpow_integral (k : ℕ) :
    ∫ g in (0:ℝ)..ν ^ 2, tauC g ^ (2 * k) * tp g = 1 / (2 * (k : ℝ) + 1) := by
  have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Ioo 0 (ν ^ 2), HasDerivAt (fun g => tauC g ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      (tauC x ^ (2 * k) * tp x) x := by
    intro x _
    have := ((tauC_hasDerivAt x).pow (2 * k + 1)).div_const (2 * (k : ℝ) + 1)
    convert this using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity)
    ((tauC_cont.pow _).div_const _).continuousOn hderiv
    (Continuous.intervalIntegrable (by have := tauC_cont; have := tp_cont; fun_prop) _ _)]
  simp [tau_g0 h0 h1 hν, tauC_zero]

end nu2

/-! ### The termwise integral representation -/

private noncomputable def aK (k : ℕ) : ℝ :=
  (Nat.choose (4 * k) k : ℝ) / ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * 16 ^ k) * (11 * (k : ℝ) ^ 2 + 8 * k + 1)

private noncomputable def cK (k : ℕ) : ℝ :=
  (Nat.choose (4 * k) k : ℝ) / ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * 16 ^ k) * (4 * (k : ℝ) + 1)

private lemma aK_nonneg (k : ℕ) : 0 ≤ aK k := by unfold aK; positivity
private lemma cK_nonneg (k : ℕ) : 0 ≤ cK k := by unfold cK; positivity

private noncomputable def phi (k : ℕ) (g : ℝ) : ℝ :=
  aK k * (∑ j ∈ Finset.range (2 * k), eF j g + 3 * ∑ j ∈ Finset.range k, eF (2 * j + 1) g)
    + cK k * (tauC g ^ (2 * k) * tp g)

section nu3
variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hν : ν ^ 3 + ν ^ 2 + ν = 1)
include h0 h1 hν

private lemma phi_nonneg (k : ℕ) {g : ℝ} (hg : g ∈ Ioo 0 (ν ^ 2)) : 0 ≤ phi k g := by
  have := aK_nonneg k
  have := cK_nonneg k
  have := tau_pos hg.1
  have := tp_pos h0 h1 hν hg.1.le hg.2.le
  have s1 : 0 ≤ ∑ j ∈ Finset.range (2 * k), eF j g :=
    Finset.sum_nonneg (fun j _ => eF_nonneg h0 h1 hν j hg)
  have s2 : 0 ≤ ∑ j ∈ Finset.range k, eF (2 * j + 1) g :=
    Finset.sum_nonneg (fun j _ => eF_nonneg h0 h1 hν _ hg)
  unfold phi
  positivity

private lemma phi_int (k : ℕ) : IntervalIntegrable (phi k) volume 0 (ν ^ 2) ∧
    ∫ g in (0:ℝ)..ν ^ 2, phi k g = term48 k := by
  have hs1 : IntervalIntegrable (fun g => ∑ j ∈ Finset.range (2 * k), eF j g) volume 0 (ν ^ 2) := by
    have := IntervalIntegrable.sum (Finset.range (2 * k)) (fun j _ => (eF_integral h0 h1 hν j).1)
    convert this using 1
    funext g
    simp [Finset.sum_apply]
  have hs2 : IntervalIntegrable (fun g => ∑ j ∈ Finset.range k, eF (2 * j + 1) g) volume 0 (ν ^ 2) := by
    have := IntervalIntegrable.sum (Finset.range k) (fun j _ => (eF_integral h0 h1 hν (2 * j + 1)).1)
    convert this using 1
    funext g
    simp [Finset.sum_apply]
  have hc : IntervalIntegrable (fun g => tauC g ^ (2 * k) * tp g) volume 0 (ν ^ 2) :=
    Continuous.intervalIntegrable (by have := tauC_cont; have := tp_cont; fun_prop) _ _
  have hA : IntervalIntegrable (fun g => ∑ j ∈ Finset.range (2 * k), eF j g
      + 3 * ∑ j ∈ Finset.range k, eF (2 * j + 1) g) volume 0 (ν ^ 2) := hs1.add (hs2.const_mul 3)
  refine ⟨(hA.const_mul (aK k)).add (hc.const_mul (cK k)), ?_⟩
  unfold phi
  rw [intervalIntegral.integral_add (hA.const_mul (aK k)) (hc.const_mul (cK k)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hs1 (hs2.const_mul 3), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => (eF_integral h0 h1 hν j).1),
    intervalIntegral.integral_finsetSum (fun j _ => (eF_integral h0 h1 hν (2 * j + 1)).1),
    tpow_integral h0 h1 hν]
  rw [Finset.sum_congr rfl (fun j _ => (eF_integral h0 h1 hν j).2),
    Finset.sum_congr rfl (fun j _ => (eF_integral h0 h1 hν (2 * j + 1)).2)]
  have hH : 3 * ∑ j ∈ Finset.range k, 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) ^ 2 = 3 / 4 * H2 k := by
    unfold H2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hH]
  unfold term48 aK cK H2
  ring

/-- `F̃(g)`: the value of `∑ a_k τ^{2k}`. -/
private noncomputable def Ft (g : ℝ) : ℝ :=
  11 / 9 * ((1 + g ^ 2) / (1 - 3 * g ^ 2)) - 4 / 9 * (1 + g ^ 2)
    - 5 / 9 * ((3 * (1 + g ^ 2) ^ 2 + 2 * (1 + g ^ 2)) / 10)

omit h0 h1 hν in
private lemma sums_g (hG : GenFun48) {g : ℝ} (hg0 : 0 ≤ g) (hc : g ^ 3 + g ^ 2 + 3 * g ≤ 1) :
    HasSum (fun k => aK k * tauC g ^ (2 * k)) (Ft g) ∧
    HasSum (fun k => cK k * tauC g ^ (2 * k)) ((1 + g ^ 2) ^ 2 / 2) := by
  obtain ⟨s1, s2, s3⟩ := hG g hg0 hc
  constructor
  · have := ((s1.mul_left (11 / 9)).sub (s2.mul_left (4 / 9))).sub (s3.mul_left (5 / 9))
    convert this using 1
    · funext k
      rw [div_pow, ← pow_mul]
      unfold aK
      have h1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
    · rfl
  · have := (s2.mul_left (-1 / 3)).add (s3.mul_left (5 / 3))
    convert this using 1
    · funext k
      rw [div_pow, ← pow_mul]
      unfold cK
      have h1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
    · ring

omit h0 h1 hν in
private lemma one_sub_Ft {g : ℝ} (hd : 1 - 3 * g ^ 2 ≠ 0) :
    1 - Ft g = (g ^ 3 - g ^ 2 + 3 * g + 1) * (g ^ 3 + g ^ 2 + 3 * g - 1) / (2 * (3 * g ^ 2 - 1)) := by
  have hX : (1 + g ^ 2) / (1 - 3 * g ^ 2) * (1 - 3 * g ^ 2) = 1 + g ^ 2 := div_mul_cancel₀ _ hd
  rw [eq_div_iff (by intro h; apply hd; linarith)]
  unfold Ft
  linear_combination (22 / 9) * hX

private lemma sum_aK (hG : GenFun48) : HasSum aK 1 := by
  have hb := g_bounds h0 h1 hν (by positivity : (0:ℝ) ≤ ν ^ 2) le_rfl
  have := (sums_g hG (by positivity : (0:ℝ) ≤ ν ^ 2) (cubic_le h0 h1 hν (by positivity) le_rfl)).1
  rw [tau_g0 h0 h1 hν] at this
  simp only [one_pow, mul_one] at this
  convert this using 1
  have h := one_sub_Ft (g := ν ^ 2) hb.2.ne'
  rw [show (ν ^ 2) ^ 3 + (ν ^ 2) ^ 2 + 3 * ν ^ 2 - 1 = 0 by linarith [cubic_g0 hν]] at h
  simp at h
  linarith

end nu3

/-! ### Pointwise sum, antiderivative -/

private noncomputable def wf (g : ℝ) : ℝ := 2 - 10 / (1 - g) + 6 / (1 + g) - 16 * g / (1 + g ^ 2)
private noncomputable def Wf (g : ℝ) : ℝ := 2 * g + 10 * log (1 - g) + 6 * log (1 + g) - 8 * log (1 + g ^ 2)
private noncomputable def fI (g : ℝ) : ℝ := log (tauC g) * wf g + 2 * (1 - 3 * g ^ 2) / (1 + g ^ 2)
private noncomputable def Vf (g : ℝ) : ℝ := 2 * g / (1 + g ^ 2)
private noncomputable def Phi (g : ℝ) : ℝ :=
  Wf g * log (tauC g) + 10 * Li2R (Vf g) + 6 * Li2R (-Vf g) - 10 * Li2R g - 6 * Li2R (-g)
    + 4 * Li2R (-g ^ 2)

section nu4
variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hν : ν ^ 3 + ν ^ 2 + ν = 1)
include h0 h1 hν

private lemma phi_hasSum (hG : GenFun48) {g : ℝ} (hg : g ∈ Ioo 0 (ν ^ 2)) :
    HasSum (fun k => phi k g) (fI g) := by
  have hgb := g_bounds h0 h1 hν hg.1.le hg.2.le
  have hT0 := tau_pos hg.1
  have hT1 := tau_lt_one h0 h1 hν hg.1.le hg.2
  obtain ⟨hA, hC⟩ := sums_g hG hg.1.le (cubic_le h0 h1 hν hg.1.le hg.2.le)
  have hA1 := sum_aK h0 h1 hν hG
  have hTne : tauC g - 1 ≠ 0 := by linarith
  have hT2ne : tauC g ^ 2 - 1 ≠ 0 := by nlinarith
  have hT1ne : 1 - tauC g ≠ 0 := by linarith
  have hT21ne : 1 - tauC g ^ 2 ≠ 0 := by nlinarith
  have key := ((hA1.sub hA).mul_right ((1 / (1 - tauC g) + 3 * tauC g / (1 - tauC g ^ 2))
    * (-log (tauC g)) * tp g)).add (hC.mul_right (tp g))
  convert key using 1
  · funext k
    unfold phi eF
    have g1 : ∑ j ∈ Finset.range (2 * k), tauC g ^ j * (-log (tauC g)) * tp g
        = (tauC g ^ (2 * k) - 1) / (tauC g - 1) * ((-log (tauC g)) * tp g) := by
      rw [← geom_sum_eq hT1.ne, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have g2 : ∑ j ∈ Finset.range k, tauC g ^ (2 * j + 1) * (-log (tauC g)) * tp g
        = tauC g * (((tauC g ^ 2) ^ k - 1) / (tauC g ^ 2 - 1)) * ((-log (tauC g)) * tp g) := by
      rw [← geom_sum_eq (by nlinarith : tauC g ^ 2 ≠ 1), Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [g1, g2, ← pow_mul]
    field_simp
    ring
  · have hc := cubic_lt h0 h1 hν hg.1.le hg.2
    have hE1 : g ^ 3 + g ^ 2 + 3 * g - 1 ≠ 0 := (by linarith : g ^ 3 + g ^ 2 + 3 * g - 1 < 0).ne
    have hE2 : g ^ 3 - g ^ 2 + 3 * g + 1 ≠ 0 := by
      have : 0 < g ^ 3 - g ^ 2 + 3 * g + 1 := by nlinarith [hg.1, hgb.1, pow_pos hg.1 3]
      exact this.ne'
    have hgm : g - 1 ≠ 0 := by linarith [hgb.1]
    have hgp : g + 1 ≠ 0 := by linarith [hg.1]
    have hP : (1 + g ^ 2) ≠ 0 := by positivity
    have e1 : 1 / (1 - tauC g) = (1 + g ^ 2) ^ 2 / ((g - 1) * (g ^ 3 + g ^ 2 + 3 * g - 1)) := by
      rw [div_eq_div_iff hT1ne (mul_ne_zero hgm hE1)]; unfold tauC; field_simp; ring
    have e2 : 3 * tauC g / (1 - tauC g ^ 2)
        = 12 * g * (1 + g ^ 2) ^ 2 / ((g - 1) * (g ^ 3 + g ^ 2 + 3 * g - 1)
          * ((g + 1) * (g ^ 3 - g ^ 2 + 3 * g + 1))) := by
      rw [div_eq_div_iff hT21ne (mul_ne_zero (mul_ne_zero hgm hE1) (mul_ne_zero hgp hE2))]
      unfold tauC; field_simp; ring
    have hF := one_sub_Ft (g := g) hgb.2.ne'
    have h3 : 3 * g ^ 2 - 1 ≠ 0 := (by linarith [hgb.2] : 3 * g ^ 2 - 1 < 0).ne
    have h3' : 1 - 3 * g ^ 2 ≠ 0 := hgb.2.ne'
    have hg1 : 1 - g ≠ 0 := by linarith [hgb.1]
    have hg2 : 1 + g ≠ 0 := by linarith [hg.1]
    have i1 : (g ^ 3 - g ^ 2 + 3 * g + 1) * (g ^ 3 + g ^ 2 + 3 * g - 1) / (2 * (3 * g ^ 2 - 1))
        * ((1 + g ^ 2) ^ 2 / ((g - 1) * (g ^ 3 + g ^ 2 + 3 * g - 1))
          + 12 * g * (1 + g ^ 2) ^ 2 / ((g - 1) * (g ^ 3 + g ^ 2 + 3 * g - 1)
            * ((g + 1) * (g ^ 3 - g ^ 2 + 3 * g + 1)))) * tp g = -wf g := by
      have hw : -wf g = 2 * (g ^ 4 + 2 * g ^ 2 + 16 * g + 1) / ((1 - g) * (1 + g) * (1 + g ^ 2)) := by
        unfold wf
        field_simp
        ring
      have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
      have hP3 : (1 + g ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hP
      have hP2 : (1 + g ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hP
      rw [hw, div_add_div _ _ (mul_ne_zero hgm hE1)
        (mul_ne_zero (mul_ne_zero hgm hE1) (mul_ne_zero hgp hE2))]
      unfold tp
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff
        (by apply_rules [mul_ne_zero, pow_ne_zero]) (by apply_rules [mul_ne_zero, pow_ne_zero])]
      ring
    have i2 : (1 + g ^ 2) ^ 2 / 2 * tp g = 2 * (1 - 3 * g ^ 2) / (1 + g ^ 2) := by
      unfold tp
      field_simp
      ring
    rw [e1, e2, hF]
    unfold fI
    linear_combination (log (tauC g)) * i1 - i2

end nu4

/-! ### The antiderivative `Phi` -/

private lemma Wf_hasDerivAt {g : ℝ} (hg : |g| < 1) : HasDerivAt Wf (wf g) g := by
  have h1 : 0 < 1 - g := by linarith [le_abs_self g]
  have h2 : 0 < 1 + g := by linarith [neg_abs_le g]
  have hP : 0 < 1 + g ^ 2 := by positivity
  have d1 := ((hasDerivAt_id' g).const_sub 1).log h1.ne'
  have d2 := ((hasDerivAt_id' g).const_add 1).log h2.ne'
  have d3 := ((hasDerivAt_pow 2 g).const_add 1).log hP.ne'
  have dl := (hasDerivAt_id' g).const_mul 2
  have total := ((dl.add (d1.const_mul 10)).add (d2.const_mul 6)).sub (d3.const_mul 8)
  refine total.congr_deriv ?_
  unfold wf
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

private lemma Vf_hasDerivAt (g : ℝ) : HasDerivAt Vf (2 * (1 - g ^ 2) / (1 + g ^ 2) ^ 2) g := by
  have hP : 0 < 1 + g ^ 2 := by positivity
  have := ((hasDerivAt_id' g).const_mul 2).div ((hasDerivAt_pow 2 g).const_add 1) hP.ne'
  refine this.congr_deriv ?_
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

private lemma Vf_lt_one {g : ℝ} (hg : g < 1) : Vf g < 1 := by
  unfold Vf
  rw [div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos (by linarith : (0:ℝ) < 1 - g)]

private lemma Vf_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ Vf g := by unfold Vf; positivity

section nu5
variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hν : ν ^ 3 + ν ^ 2 + ν = 1)
include h0 h1 hν

private lemma Phi_hasDerivAt {g : ℝ} (hg : g ∈ Ioo 0 (ν ^ 2)) : HasDerivAt Phi (fI g) g := by
  have hg0 := hg.1
  have hgb := (g_bounds h0 h1 hν hg.1.le hg.2.le).1
  have hP : 0 < 1 + g ^ 2 := by positivity
  have hV0 : 0 < Vf g := by unfold Vf; positivity
  have hV1 : Vf g < 1 := Vf_lt_one (by linarith)
  have hVa : |Vf g| < 1 := abs_lt.mpr ⟨by linarith, hV1⟩
  have hVna : |-Vf g| < 1 := by rwa [abs_neg]
  have hga : |g| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hgna : |-g| < 1 := by rwa [abs_neg]
  have hg2a : |-g ^ 2| < 1 := by
    rw [abs_neg, abs_pow]; nlinarith [abs_nonneg g]
  have dW := Wf_hasDerivAt hga
  have dL := (tauC_hasDerivAt g).log (tau_pos hg0).ne'
  have hV := Vf_hasDerivAt g
  have e1 := (li2_hasDerivAt hVa).comp g hV
  have e2 := (li2_hasDerivAt hVna).comp g hV.neg
  have e3 := li2_hasDerivAt hga
  have e4 := (li2_hasDerivAt hgna).comp g (hasDerivAt_neg g)
  have e5 := (li2_hasDerivAt hg2a).comp g ((hasDerivAt_pow 2 g).neg)
  have total := (((((dW.mul dL).add (e1.const_mul 10)).add (e2.const_mul 6)).sub
    (e3.const_mul 10)).sub (e4.const_mul 6)).add (e5.const_mul 4)
  refine total.congr_deriv ?_
  rw [DL_eq hVa hV0.ne', DL_eq hVna (neg_ne_zero.mpr hV0.ne'), DL_eq hga hg0.ne',
    DL_eq hgna (neg_ne_zero.mpr hg0.ne'), DL_eq hg2a (neg_ne_zero.mpr (pow_pos hg0 2).ne')]
  have hlV : log (1 - Vf g) = 2 * log (1 - g) - log (1 + g ^ 2) := by
    have : 1 - Vf g = (1 - g) ^ 2 / (1 + g ^ 2) := by unfold Vf; field_simp; ring
    rw [this, Real.log_div (by nlinarith) hP.ne', Real.log_pow]
    push_cast; ring
  have hlV' : log (1 - -Vf g) = 2 * log (1 + g) - log (1 + g ^ 2) := by
    have : 1 - -Vf g = (1 + g) ^ 2 / (1 + g ^ 2) := by unfold Vf; field_simp; ring
    rw [this, Real.log_div (by nlinarith) hP.ne', Real.log_pow]
    push_cast; ring
  rw [hlV, hlV', show (1:ℝ) - -g = 1 + g by ring, show (1:ℝ) - -g ^ 2 = 1 + g ^ 2 by ring]
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one]
  unfold fI Wf wf
  generalize log (tauC g) = ℓ
  generalize log (1 - g) = a
  generalize log (1 + g) = b
  generalize log (1 + g ^ 2) = c
  have hg1 : 1 - g ≠ 0 := by linarith
  have hg2 : 1 + g ≠ 0 := by linarith
  unfold tp tauC Vf
  field_simp
  ring

private lemma WL_cont : ContinuousOn (fun g => Wf g * log (tauC g)) (Icc 0 (ν ^ 2)) := by
  have hsub : Icc 0 (ν ^ 2) ⊆ Ioo (-1/2 : ℝ) (1/2) := by
    intro x hx
    have := (g_bounds h0 h1 hν hx.1 hx.2).1
    exact ⟨by linarith [hx.1], by linarith⟩
  have hWc : ContinuousOn Wf (Ioo (-1/2 : ℝ) (1/2)) := fun x hx =>
    (Wf_hasDerivAt (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousAt.continuousWithinAt
  have hWd : DifferentiableAt ℝ Wf 0 := (Wf_hasDerivAt (by norm_num)).differentiableAt
  have hds : ContinuousOn (dslope Wf 0) (Ioo (-1/2 : ℝ) (1/2)) :=
    (continuousOn_dslope (Ioo_mem_nhds (by norm_num) (by norm_num))).2 ⟨hWc, hWd⟩
  have hlog : ContinuousOn (fun x : ℝ => log 4 - 2 * log (1 + x ^ 2)) (Icc 0 (ν ^ 2)) := by
    refine (continuousOn_const.sub (continuousOn_const.mul ?_))
    exact ContinuousOn.log (by fun_prop) (fun x _ => by positivity)
  have hc : ContinuousOn (fun x => dslope Wf 0 x * (x * log x) + Wf x * (log 4 - 2 * log (1 + x ^ 2)))
      (Icc 0 (ν ^ 2)) :=
    ((hds.mono hsub).mul Real.continuous_mul_log.continuousOn).add ((hWc.mono hsub).mul hlog)
  refine hc.congr (fun x hx => ?_)
  have hW0 : Wf 0 = 0 := by simp [Wf]
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h
    simp [hW0]
  · have hP : (1 + x ^ 2) ≠ 0 := by positivity
    show Wf x * log (tauC x) = dslope Wf 0 x * (x * log x) + Wf x * (log 4 - 2 * log (1 + x ^ 2))
    rw [dslope_of_ne _ h.ne', slope_def_field, hW0]
    have : log (tauC x) = log 4 + log x - 2 * log (1 + x ^ 2) := by
      unfold tauC
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) h.ne', Real.log_pow]
      push_cast; ring
    rw [this]
    field_simp
    ring

private lemma Phi_cont : ContinuousOn Phi (Icc 0 (ν ^ 2)) := by
  intro x hx
  have hb := (g_bounds h0 h1 hν hx.1 hx.2).1
  have hVa : |Vf x| < 1 := abs_lt.mpr ⟨by linarith [Vf_nonneg hx.1], Vf_lt_one (by linarith)⟩
  have hVna : |-Vf x| < 1 := by rwa [abs_neg]
  have hga : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith⟩
  have hgna : |-x| < 1 := by rwa [abs_neg]
  have hg2a : |-x ^ 2| < 1 := by
    rw [abs_neg, abs_pow]; nlinarith [abs_nonneg x]
  have cV : ContinuousAt Vf x := (Vf_hasDerivAt x).continuousAt
  have c1 : ContinuousWithinAt (fun y => Li2R (Vf y)) (Icc 0 (ν ^ 2)) x :=
    (ContinuousAt.comp (g := Li2R) (f := Vf) (li2_hasDerivAt hVa).continuousAt cV).continuousWithinAt
  have c2 : ContinuousWithinAt (fun y => Li2R (-Vf y)) (Icc 0 (ν ^ 2)) x :=
    (ContinuousAt.comp (g := Li2R) (f := fun y => -Vf y) (li2_hasDerivAt hVna).continuousAt cV.neg).continuousWithinAt
  have c3 : ContinuousWithinAt Li2R (Icc 0 (ν ^ 2)) x :=
    (li2_hasDerivAt hga).continuousAt.continuousWithinAt
  have c4 : ContinuousWithinAt (fun y => Li2R (-y)) (Icc 0 (ν ^ 2)) x :=
    (ContinuousAt.comp (g := Li2R) (f := fun y : ℝ => -y) (li2_hasDerivAt hgna).continuousAt continuousAt_neg).continuousWithinAt
  have c5 : ContinuousWithinAt (fun y => Li2R (-y ^ 2)) (Icc 0 (ν ^ 2)) x :=
    (ContinuousAt.comp (g := Li2R) (f := fun y : ℝ => -y ^ 2) (li2_hasDerivAt hg2a).continuousAt (by fun_prop)).continuousWithinAt
  exact (((((WL_cont h0 h1 hν x hx).add (c1.const_mul 10)).add (c2.const_mul 6)).sub
    (c3.const_mul 10)).sub (c4.const_mul 6)).add (c5.const_mul 4)

end nu5

/-- Piece 48B (series to dilogarithms). -/
theorem piece48B (hG : GenFun48) (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) (hν : ν ^ 3 + ν ^ 2 + ν = 1) :
    HasSum term48 (-Q48 ν) := by
  have hb : (0:ℝ) ≤ ν ^ 2 := by positivity
  have hfnn : ∀ g ∈ Ioo 0 (ν ^ 2), 0 ≤ fI g := fun g hg =>
    (phi_hasSum h0 h1 hν hG hg).nonneg (fun k => phi_nonneg h0 h1 hν k hg)
  have hfI : IntervalIntegrable fI volume 0 (ν ^ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg (Phi_cont h0 h1 hν)
        (fun g hg => Phi_hasDerivAt h0 h1 hν hg) hfnn)
  have hsum := hasSum_integral_mono hb phi fI (fun k g hg => phi_nonneg h0 h1 hν k hg)
    (fun k => (phi_int h0 h1 hν k).1) hfI (fun g hg => phi_hasSum h0 h1 hν hG hg)
  have e : (fun k => ∫ g in (0:ℝ)..ν ^ 2, phi k g) = term48 :=
    funext fun k => (phi_int h0 h1 hν k).2
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (Phi_cont h0 h1 hν)
    (fun g hg => Phi_hasDerivAt h0 h1 hν hg) hfI] at hsum
  convert hsum using 1
  have hP0 : Phi 0 = 0 := by simp [Phi, Wf, Vf, tauC_zero, li2_zero]
  have hV : Vf (ν ^ 2) = ν := by
    unfold Vf
    rw [show 1 + (ν ^ 2) ^ 2 = 2 * ν by rw [← nu4 hν]; ring]
    field_simp
  have hνa : |ν| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
  have hPg : Phi (ν ^ 2) = -Q48 ν := by
    unfold Phi Q48
    rw [tau_g0 h0 h1 hν, Real.log_one, hV, li2_dup hνa, show -(ν ^ 2) ^ 2 = -ν ^ 4 by ring]
    ring
  rw [hP0, hPg, sub_zero]

end Sun423
