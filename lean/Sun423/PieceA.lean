module

public import Sun423.Eq423Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

private noncomputable def zz (m : ℝ) : ℝ := -(mu m) / 2
private noncomputable def bb (n : ℕ) : ℝ := ∫ m in (0 : ℝ)..1, zz m ^ n / (1 + m)
private noncomputable def hh (n : ℕ) : ℝ := (harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)
private noncomputable def Bt (n j : ℕ) : ℝ :=
  ((3 * n + j).factorial : ℝ) * (n.factorial : ℝ) / ((4 * n + j + 1).factorial : ℝ)
private noncomputable def tt (n : ℕ) : ℝ :=
  (-1 / 2) ^ (n + 1) * Bt n 3 / ((3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2))

private lemma Bt1 (n : ℕ) : Bt n 1 = Bt n 0 * (3 * n + 1) / (4 * n + 2) := by
  unfold Bt
  rw [show 4 * n + 1 + 1 = (4 * n + 0 + 1) + 1 by ring, show 3 * n + 1 = (3 * n + 0) + 1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have : ((4 * n + 0 + 1).factorial : ℝ) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

private lemma Bt2 (n : ℕ) : Bt n 2 = Bt n 1 * (3 * n + 2) / (4 * n + 3) := by
  unfold Bt
  rw [show 4 * n + 2 + 1 = (4 * n + 1 + 1) + 1 by ring, show 3 * n + 2 = (3 * n + 1) + 1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have : ((4 * n + 1 + 1).factorial : ℝ) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma Bt3 (n : ℕ) : Bt n 3 = Bt n 2 * (3 * n + 3) / (4 * n + 4) := by
  unfold Bt
  rw [show 4 * n + 3 + 1 = (4 * n + 2 + 1) + 1 by ring, show 3 * n + 3 = (3 * n + 2) + 1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have : ((4 * n + 2 + 1).factorial : ℝ) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 4) ≠ 0 := by positivity
  field_simp
  ring

private lemma term_eq (n : ℕ) :
    term423 n = (PA ((n : ℝ) + 1) * hh n
      - (209 * ((n : ℝ) + 1) ^ 2 - 113 * ((n : ℝ) + 1) + 18) / (2 * ((n : ℝ) + 1))) * tt n := by
  unfold term423 tt Bt hh
  rw [Nat.cast_choose ℝ (by omega : n + 1 ≤ 4 * (n + 1))]
  rw [show 4 * (n + 1) - (n + 1) = 3 * n + 3 by omega, show 4 * (n + 1) = 4 * n + 3 + 1 by ring,
    Nat.factorial_succ n]
  push_cast
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hf1 : ((4 * n + 3 + 1).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((3 * n + 3).factorial : ℝ) ≠ 0 := by positivity
  have hf3 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((-2 : ℝ)) ^ (n + 1) ≠ 0 := by positivity
  have e1 : 3 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith
  have e2 : 3 * ((n : ℝ) + 1) - 2 ≠ 0 := by linarith
  have e : ((-1 / 2 : ℝ)) ^ (n + 1) = 1 / (-2) ^ (n + 1) := by
    rw [show (-1 / 2 : ℝ) = 1 / (-2) by norm_num, one_div_pow]
  rw [e]
  field_simp

private lemma ib (n j : ℕ) : ∫ m in (0 : ℝ)..1, m ^ (3 * n + j) * (1 - m) ^ n = Bt n j := by
  rw [integral_pow_mul_one_sub_pow, Bt, show 3 * n + j + n + 1 = 4 * n + j + 1 by ring]

private lemma ip (n j : ℕ) : IntervalIntegrable (fun m : ℝ => m ^ (3 * n + j) * (1 - m) ^ n) volume 0 1 :=
  (by fun_prop : Continuous fun m : ℝ => m ^ (3 * n + j) * (1 - m) ^ n).intervalIntegrable _ _

private lemma zz_pow (m : ℝ) (n : ℕ) : zz m ^ n = (-1 / 2) ^ n * (m ^ (3 * n) * (1 - m) ^ n) := by
  unfold zz mu
  rw [show -(m ^ 3 * (1 - m)) / 2 = (-1 / 2) * (m ^ 3 * (1 - m)) by ring, mul_pow, mul_pow, ← pow_mul]

private lemma split_alg (n : ℕ) :
    (209 * ((n : ℝ) + 1) ^ 2 - 113 * ((n : ℝ) + 1) + 18) / (2 * ((n : ℝ) + 1)) * tt n
      = 9 / 2 * ((-1 / 2) ^ (n + 1) * Bt n 3 / ((n : ℝ) + 1))
        + (-1 / 2) ^ (n + 1) * (18 * Bt n 0 - 24 * Bt n 1) := by
  unfold tt
  rw [Bt3, Bt2, Bt1]
  rw [show 3 * ((n : ℝ) + 1) - 1 = 3 * n + 2 by ring, show 3 * ((n : ℝ) + 1) - 2 = 3 * n + 1 by ring]
  have : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 4) ≠ 0 := by positivity
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma tele_alg (n : ℕ) :
    3 * ((-1 / 2) ^ n / 2 * ((-2) * Bt n 0 + 2 * Bt n 1 + (-2) * Bt n 2 + Bt n 3))
      = PA ((n : ℝ) + 1) * tt n := by
  unfold tt PA
  rw [Bt3, Bt2, Bt1, pow_succ]
  rw [show 3 * ((n : ℝ) + 1) - 1 = 3 * n + 2 by ring, show 3 * ((n : ℝ) + 1) - 2 = 3 * n + 1 by ring]
  have : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 4) ≠ 0 := by positivity
  field_simp
  ring

private lemma bb_int (k : ℕ) : IntervalIntegrable (fun m => zz m ^ k / (1 + m)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  have hz : Continuous zz := by unfold zz mu; fun_prop
  refine ContinuousOn.div (hz.pow k).continuousOn
    (by fun_prop : Continuous fun m : ℝ => 1 + m).continuousOn ?_
  intro m hm
  rw [uIcc_of_le zero_le_one] at hm
  have h2 : (1 : ℝ) + m ≠ 0 := by linarith [hm.1]
  exact h2

private lemma tele (n : ℕ) : 3 * (bb (n + 1) - bb n) = PA ((n : ℝ) + 1) * tt n := by
  rw [← tele_alg]
  unfold bb
  rw [← intervalIntegral.integral_sub (bb_int _) (bb_int _)]
  rw [intervalIntegral.integral_congr (g := fun m => (-1 / 2) ^ n / 2 *
      ((-2) * (m ^ (3 * n + 0) * (1 - m) ^ n) + 2 * (m ^ (3 * n + 1) * (1 - m) ^ n)
        + (-2) * (m ^ (3 * n + 2) * (1 - m) ^ n) + m ^ (3 * n + 3) * (1 - m) ^ n)) (fun m hm => ?_)]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((((ip n 0).const_mul (-2)).add ((ip n 1).const_mul 2)).add
        ((ip n 2).const_mul (-2))) (ip n 3),
      intervalIntegral.integral_add (((ip n 0).const_mul (-2)).add ((ip n 1).const_mul 2))
        ((ip n 2).const_mul (-2)),
      intervalIntegral.integral_add ((ip n 0).const_mul (-2)) ((ip n 1).const_mul 2)]
    simp only [intervalIntegral.integral_const_mul, ib]
  · rw [uIcc_of_le zero_le_one] at hm
    have h1 : 1 + m ≠ 0 := by linarith [hm.1]
    simp only
    rw [zz_pow, zz_pow]
    simp only [add_zero]
    field_simp
    ring

private lemma zz_cont : Continuous zz := by unfold zz mu; fun_prop

private lemma mu_bd {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ mu t ∧ mu t ≤ 1 := by
  unfold mu
  exact ⟨mul_nonneg (pow_nonneg h0 3) (by linarith),
    mul_le_one₀ (pow_le_one₀ h0 h1) (by linarith) (by linarith)⟩

private lemma zz_abs {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |zz t| ≤ 1 / 2 := by
  obtain ⟨a, b⟩ := mu_bd h0 h1
  unfold zz
  rw [abs_le]; constructor <;> linarith

private lemma zz_pow_abs {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (n : ℕ) : |zz t ^ n| ≤ (1 / 2) ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (zz_abs h0 h1) n

private lemma half_pow_succ_le (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n := by
  rw [pow_succ]; have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n; linarith

private lemma hasSum_int_geom (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (C : ℝ)
    (hmeas : ∀ n, Measurable (F n))
    (hbound : ∀ n, ∀ t ∈ Ioc (0 : ℝ) 1, |F n t| ≤ C * (1 / 2) ^ n)
    (hsum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => F n t) (f t)) :
    HasSum (fun n => ∫ t in (0 : ℝ)..1, F n t) (∫ t in (0 : ℝ)..1, f t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => C * (1 / 2 : ℝ) ^ n) (fun n => (hmeas n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]; exact hbound n t ht))
    (Filter.Eventually.of_forall (fun t _ =>
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C))
    intervalIntegrable_const ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t h1 ht
  rw [uIoc_of_le zero_le_one] at ht
  exact hsum t ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩

private lemma hasSum_Y : HasSum (fun n => bb n / (2 * (n : ℝ) + 1)) Y1A := by
  have key := hasSum_int_geom (fun n t => zz t ^ n / (1 + t) / (2 * (n : ℝ) + 1))
    (fun t => arctan (√(mu t / 2)) / √(mu t / 2) / (1 + t)) 1
    (fun n => ((zz_cont.measurable.pow_const n).div (measurable_const.add measurable_id)).div_const _)
    (fun n t ht => by
      have h1 : 1 ≤ 1 + t := by linarith [ht.1]
      have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      rw [abs_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + t),
        abs_of_pos (by linarith : (0 : ℝ) < 2 * (n : ℝ) + 1), one_mul]
      have h3 := zz_pow_abs ht.1.le ht.2 n
      have h4 : |zz t ^ n| / (1 + t) ≤ |zz t ^ n| := div_le_self (abs_nonneg _) h1
      have h5 : |zz t ^ n| / (1 + t) / (2 * (n : ℝ) + 1) ≤ |zz t ^ n| / (1 + t) :=
        div_le_self (div_nonneg (abs_nonneg _) (by linarith)) h2
      linarith)
    (fun t ht => by
      obtain ⟨a, b⟩ := mu_bd ht.1.le ht.2.le
      have hmu : 0 < mu t := by unfold mu; exact mul_pos (pow_pos ht.1 3) (by linarith [ht.2])
      set u := √(mu t / 2) with hu
      have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hu2 : u ^ 2 = mu t / 2 := Real.sq_sqrt (by linarith)
      have hu1 : ‖u‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_pos hu0]
        nlinarith
      have H := ((Real.hasSum_arctan hu1).div_const u).div_const (1 + t)
      convert H using 1
      funext n
      have ht1 : (1 + t) ≠ 0 := by linarith [ht.1]
      have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      rw [pow_succ, pow_mul, hu2]
      unfold zz
      rw [show -mu t / 2 = (-1) * (mu t / 2) by ring, mul_pow]
      push_cast
      field_simp)
  unfold Y1A
  convert key using 1
  funext n
  unfold bb
  rw [intervalIntegral.integral_div]

private lemma hasSum_Lam : HasSum (fun n => bb (n + 1) / ((n : ℝ) + 1)) Lam0A := by
  have key := hasSum_int_geom (fun n t => zz t ^ (n + 1) / (1 + t) / ((n : ℝ) + 1))
    (fun t => -log (1 + mu t / 2) / (1 + t)) 1
    (fun n => ((zz_cont.measurable.pow_const _).div (measurable_const.add measurable_id)).div_const _)
    (fun n t ht => by
      have h1 : 1 ≤ 1 + t := by linarith [ht.1]
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      rw [abs_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + t),
        abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1), one_mul]
      have h3 := zz_pow_abs ht.1.le ht.2 (n + 1)
      have h4 : |zz t ^ (n + 1)| / (1 + t) ≤ |zz t ^ (n + 1)| := div_le_self (abs_nonneg _) h1
      have h5 : |zz t ^ (n + 1)| / (1 + t) / ((n : ℝ) + 1) ≤ |zz t ^ (n + 1)| / (1 + t) :=
        div_le_self (div_nonneg (abs_nonneg _) (by linarith)) h2
      have := half_pow_succ_le n
      linarith)
    (fun t ht => by
      have hz : |zz t| < 1 := (zz_abs ht.1.le ht.2.le).trans_lt (by norm_num)
      have H := (Real.hasSum_pow_div_log_of_abs_lt_one hz).div_const (1 + t)
      convert H using 1
      · funext n; ring
      · unfold zz; ring_nf)
  unfold Lam0A
  rw [← intervalIntegral.integral_neg]
  simp_rw [← neg_div]
  convert key using 1
  funext n
  unfold bb
  rw [intervalIntegral.integral_div]

private lemma hasSum_L : HasSum (fun n => (-1 / 2) ^ (n + 1) * Bt n 3 / ((n : ℝ) + 1)) L0A := by
  have key := hasSum_int_geom
    (fun n t => (-1 / 2) ^ (n + 1) * (t ^ (3 * n + 3) * (1 - t) ^ n) / ((n : ℝ) + 1))
    (fun t => -log (1 + mu t / 2) / (1 - t)) 1
    (fun n => ((by fun_prop : Continuous fun t : ℝ =>
      (-1 / 2) ^ (n + 1) * (t ^ (3 * n + 3) * (1 - t) ^ n))).measurable.div_const _)
    (fun n t ht => by
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hP0 : 0 ≤ t ^ (3 * n + 3) * (1 - t) ^ n :=
        mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (by linarith [ht.2]) _)
      have hP1 : t ^ (3 * n + 3) * (1 - t) ^ n ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ ht.1.le ht.2) (pow_nonneg (by linarith [ht.2]) _)
          (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hP0,
        abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1), one_mul,
        show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have hx : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
      have h4 : (1 / 2 : ℝ) ^ (n + 1) * (t ^ (3 * n + 3) * (1 - t) ^ n) ≤ (1 / 2) ^ (n + 1) :=
        mul_le_of_le_one_right hx hP1
      have h5 := div_le_self (mul_nonneg hx hP0) h2
      have := half_pow_succ_le n
      linarith)
    (fun t ht => by
      have hz : |zz t| < 1 := (zz_abs ht.1.le ht.2.le).trans_lt (by norm_num)
      have H := (Real.hasSum_pow_div_log_of_abs_lt_one hz).div_const (1 - t)
      have ht1 : (1 - t) ≠ 0 := by linarith [ht.2]
      convert H using 1
      · funext n
        rw [zz_pow]
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      · unfold zz; ring_nf)
  unfold L0A
  rw [← intervalIntegral.integral_neg]
  simp_rw [← neg_div]
  convert key using 1
  funext n
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, ib]

private lemma hasSum_R : HasSum (fun n => (-1 / 2) ^ (n + 1) * (18 * Bt n 0 - 24 * Bt n 1)) R1A := by
  have key := hasSum_int_geom
    (fun n t => (-1 / 2) ^ (n + 1) * (18 * (t ^ (3 * n + 0) * (1 - t) ^ n)
      - 24 * (t ^ (3 * n + 1) * (1 - t) ^ n)))
    (fun t => (24 * t - 18) / (2 + mu t)) 42
    (fun n => (by fun_prop : Continuous fun t : ℝ => (-1 / 2) ^ (n + 1) * (18 * (t ^ (3 * n + 0)
      * (1 - t) ^ n) - 24 * (t ^ (3 * n + 1) * (1 - t) ^ n))).measurable)
    (fun n t ht => by
      have hP : ∀ j, 0 ≤ t ^ (3 * n + j) * (1 - t) ^ n ∧ t ^ (3 * n + j) * (1 - t) ^ n ≤ 1 :=
        fun j => ⟨mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (by linarith [ht.2]) _),
          mul_le_one₀ (pow_le_one₀ ht.1.le ht.2) (pow_nonneg (by linarith [ht.2]) _)
          (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))⟩
      obtain ⟨a0, a1⟩ := hP 0
      obtain ⟨b0, b1⟩ := hP 1
      rw [abs_mul, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have hx : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
      have hq : |18 * (t ^ (3 * n + 0) * (1 - t) ^ n) - 24 * (t ^ (3 * n + 1) * (1 - t) ^ n)| ≤ 42 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have := mul_le_mul_of_nonneg_left hq hx
      have := half_pow_succ_le n
      nlinarith)
    (fun t ht => by
      obtain ⟨a, b⟩ := mu_bd ht.1.le ht.2.le
      have hz : |zz t| < 1 := (zz_abs ht.1.le ht.2.le).trans_lt (by norm_num)
      have H := (hasSum_geometric_of_abs_lt_one hz).mul_left ((-1 / 2) * (18 - 24 * t))
      convert H using 1
      · funext n
        rw [zz_pow]
        simp only [add_zero]
        ring
      · have h2 : (2 + mu t) ≠ 0 := by linarith
        unfold zz
        rw [show 1 - -mu t / 2 = (2 + mu t) / 2 by ring, inv_div]
        field_simp
        ring)
  unfold R1A
  convert key using 1
  funext n
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((ip n 0).const_mul 18) ((ip n 1).const_mul 24),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ib, ib]

private lemma harm_le (a j : ℕ) : (harmonic a : ℝ) ≤ (harmonic (a + j) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, harmonic_succ]
    push_cast
    have : (0 : ℝ) ≤ ((a : ℝ) + j + 1)⁻¹ := by positivity
    linarith

private lemma hh_succ (n : ℕ) :
    hh (n + 1) = hh n + (1 / (2 * (n : ℝ) + 3) - 1 / (2 * ((n : ℝ) + 1))) := by
  unfold hh
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring]
  simp only [harmonic_succ]
  push_cast
  have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma hh_zero : hh 0 = 1 := by
  unfold hh; simp [harmonic]

private lemma hh_abs (n : ℕ) : |hh n| ≤ 1 := by
  have h0 : 0 ≤ hh n := by
    unfold hh
    have := harm_le n (n + 1)
    rw [show n + (n + 1) = 2 * n + 1 by ring] at this
    linarith
  have h1 : hh n ≤ 1 := by
    induction n with
    | zero => rw [hh_zero]
    | succ k ih =>
      rw [hh_succ]
      have : 1 / (2 * (k : ℝ) + 3) ≤ 1 / (2 * ((k : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h0' : 0 ≤ hh k := by
        unfold hh
        have := harm_le k (k + 1)
        rw [show k + (k + 1) = 2 * k + 1 by ring] at this
        linarith
      linarith [ih h0']
  rw [abs_le]; constructor <;> linarith

private lemma sbp (b : ℕ → ℝ) (Y Λ : ℝ) (hb : ∀ n, |b n| ≤ (1 / 2) ^ n)
    (hY : HasSum (fun n => b n / (2 * (n : ℝ) + 1)) Y)
    (hL : HasSum (fun n => b (n + 1) / ((n : ℝ) + 1)) Λ) :
    HasSum (fun n => 3 * (b (n + 1) - b n) * hh n) (-3 * Y + 3 / 2 * Λ) := by
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have sumS : Summable (fun n => b n * hh n) := by
    refine Summable.of_norm_bounded hg (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have := hh_abs n; have := hb n
    nlinarith [abs_nonneg (b n), abs_nonneg (hh n)]
  have sumT : Summable (fun n => b (n + 1) * hh n) := by
    refine Summable.of_norm_bounded hg (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have := hh_abs n; have := hb (n + 1); have := half_pow_succ_le n
    nlinarith [abs_nonneg (b (n + 1)), abs_nonneg (hh n)]
  have h1 : HasSum (fun n => b (n + 1) * hh (n + 1)) (∑' n, b n * hh n - b 0 * hh 0) := by
    have := (hasSum_nat_add_iff' 1).mpr sumS.hasSum
    simpa using this
  have hY' : HasSum (fun n => b (n + 1) / (2 * ((n : ℝ) + 1) + 1)) (Y - b 0) := by
    have := (hasSum_nat_add_iff' 1).mpr hY
    simpa using this
  have h2 : HasSum (fun n => b (n + 1) * hh (n + 1))
      (∑' n, b (n + 1) * hh n + (Y - b 0) - Λ / 2) := by
    have := (sumT.hasSum.add hY').sub (hL.div_const 2)
    convert this using 1
    funext n
    rw [hh_succ]
    have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have e := h1.unique h2
  rw [hh_zero] at e
  have := (sumT.hasSum.sub sumS.hasSum).mul_left 3
  convert this using 1
  · funext n; ring
  · linarith

theorem pieceA : HasSum term423 (-3 * Y1A + 3 / 2 * Lam0A - 9 / 2 * L0A - R1A) := by
  have hb : ∀ n, |bb n| ≤ (1 / 2) ^ n := by
    intro n
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun m => zz m ^ n / (1 + m)) (C := (1 / 2) ^ n) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)]
        have h3 := zz_pow_abs ht.1.le ht.2 n
        have h4 : |zz t ^ n| / (1 + t) ≤ |zz t ^ n| := div_le_self (abs_nonneg _) (by linarith [ht.1])
        linarith)
    rw [Real.norm_eq_abs] at this
    simpa [bb] using this
  have H := ((sbp bb Y1A Lam0A hb hasSum_Y hasSum_Lam).sub (hasSum_L.mul_left (9 / 2))).sub hasSum_R
  convert H using 1
  · funext n
    linear_combination term_eq n - hh n * tele n - split_alg n

end Sun423
