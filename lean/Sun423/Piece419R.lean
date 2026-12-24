module

public import Sun423.Eq419Defs

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

private noncomputable def zz (m : ℝ) : ℝ := 9 * mu m
private noncomputable def gam (m : ℝ) : ℝ := 3 * m ^ 2 - 6 * m + 2
private noncomputable def bb (n : ℕ) : ℝ := ∫ m in (0 : ℝ)..1, zz m ^ n * om9 m
private noncomputable def hh (n : ℕ) : ℝ := (harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)
private noncomputable def hc (n : ℕ) : ℝ := (harmonic (4 * n + 3) : ℝ) - (harmonic n : ℝ)
private noncomputable def Bt (n j : ℕ) : ℝ :=
  ((3 * n + j).factorial : ℝ) * (n.factorial : ℝ) / ((4 * n + j + 1).factorial : ℝ)
private noncomputable def tt (n : ℕ) : ℝ :=
  9 ^ n * Bt n 3 / ((3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2))

private lemma Bt1 (n : ℕ) : Bt n 1 = Bt n 0 * (3 * n + 1) / (4 * n + 2) := by
  unfold Bt
  rw [show 4 * n + 1 + 1 = (4 * n + 0 + 1) + 1 by ring, show 3 * n + 1 = (3 * n + 0) + 1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have : ((4 * n + 0 + 1).factorial : ℝ) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring_nf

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

private lemma denom_eq (n : ℕ) :
    (((n : ℝ) + 1) * (3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2)
        * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ))
      = (3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2) / Bt n 3 := by
  unfold Bt
  rw [Nat.cast_choose ℝ (by omega : n + 1 ≤ 4 * (n + 1))]
  rw [show 4 * (n + 1) - (n + 1) = 3 * n + 3 by omega, show 4 * (n + 1) = 4 * n + 3 + 1 by ring,
    Nat.factorial_succ n]
  push_cast
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hf1 : ((4 * n + 3 + 1).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((3 * n + 3).factorial : ℝ) ≠ 0 := by positivity
  have hf3 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma term_eq421 (n : ℕ) :
    term421 n = (P9 ((n : ℝ) + 1) * (3 * hh n - (harmonic n : ℝ)) + 12 * (4 * ((n : ℝ) + 1) - 1))
      * tt n := by
  unfold term421 tt hh
  rw [denom_eq]
  have hB : Bt n 3 ≠ 0 := by unfold Bt; positivity
  have e1 : 3 * ((n : ℝ) + 1) - 1 ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have e2 : 3 * ((n : ℝ) + 1) - 2 ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  field_simp
  ring

private lemma term_eq422 (n : ℕ) :
    term422 n = (P9 ((n : ℝ) + 1) * (8 * hc n - 9 * hh n - (harmonic n : ℝ))
      - 160 * ((n : ℝ) + 1) + 84) * tt n := by
  unfold term422 tt hh hc
  rw [denom_eq]
  have hB : Bt n 3 ≠ 0 := by unfold Bt; positivity
  have e1 : 3 * ((n : ℝ) + 1) - 1 ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have e2 : 3 * ((n : ℝ) + 1) - 2 ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  field_simp
  ring

private lemma ib (n j : ℕ) : ∫ m in (0 : ℝ)..1, m ^ (3 * n + j) * (1 - m) ^ n = Bt n j := by
  rw [integral_pow_mul_one_sub_pow, Bt, show 3 * n + j + n + 1 = 4 * n + j + 1 by ring]

private lemma ip (n j : ℕ) : IntervalIntegrable (fun m : ℝ => m ^ (3 * n + j) * (1 - m) ^ n) volume 0 1 :=
  (by fun_prop : Continuous fun m : ℝ => m ^ (3 * n + j) * (1 - m) ^ n).intervalIntegrable _ _

private lemma ibl (n j : ℕ) : ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ (3 * n + j) * log t
    = -(Bt n j) * ((harmonic (4 * n + j + 1) : ℝ) - (harmonic n : ℝ)) := by
  rw [integral_pow_mul_one_sub_pow_mul_log, Bt, show n + (3 * n + j) + 1 = 4 * n + j + 1 by ring,
    mul_comm ((n.factorial : ℝ))]

private lemma ipl (n j : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * (1 - t) ^ (3 * n + j) * log t) volume 0 1 :=
  intervalIntegrable_cont_mul_log (f := fun t : ℝ => t ^ n * (1 - t) ^ (3 * n + j)) (by fun_prop)

private lemma zz_pow (m : ℝ) (n : ℕ) : zz m ^ n = 9 ^ n * (m ^ (3 * n) * (1 - m) ^ n) := by
  unfold zz mu
  rw [mul_pow, mul_pow, ← pow_mul]

private lemma den_pos (m : ℝ) : 13 / 256 ≤ 1 - 9 * mu m := by
  unfold mu
  have h1 : 0 ≤ m ^ 2 + m / 2 + 3 / 16 := by nlinarith [sq_nonneg (m + 1 / 4)]
  nlinarith [mul_nonneg (sq_nonneg (m - 3 / 4)) h1]

private lemma om9_cont : Continuous om9 := by
  have c1 : Continuous fun m : ℝ => 3 * m ^ 2 - 6 * m + 2 := by fun_prop
  have c2 : Continuous fun m : ℝ => 1 - 9 * mu m := by unfold mu; fun_prop
  exact c1.div c2 (fun m => by linarith [den_pos m])

private lemma zz_cont : Continuous zz := by unfold zz mu; fun_prop

private lemma zz_bd {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ zz t ∧ zz t ≤ 243 / 256 := by
  have := den_pos t
  unfold zz
  refine ⟨?_, by linarith⟩
  unfold mu
  have : 0 ≤ t ^ 3 * (1 - t) := mul_nonneg (pow_nonneg h0 3) (by linarith)
  linarith

private lemma zz_pow_abs {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (n : ℕ) :
    |zz t ^ n| ≤ (243 / 256) ^ n := by
  obtain ⟨a, b⟩ := zz_bd h0 h1
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg a]; exact b) n

private lemma gam_abs {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |gam t| ≤ 2 := by
  unfold gam
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma om9_abs {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |om9 t| ≤ 40 := by
  have hd := den_pos t
  have hg := gam_abs h0 h1
  unfold gam at hg
  unfold om9
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - 9 * mu t), div_le_iff₀ (by linarith)]
  linarith

private lemma om9_gam (m : ℝ) : om9 m * (1 - zz m) = gam m := by
  have := den_pos m
  have h : 1 - 9 * mu m ≠ 0 := by linarith
  unfold om9 zz gam
  field_simp

private lemma r_pow_succ_le (n : ℕ) : (243 / 256 : ℝ) ^ (n + 1) ≤ (243 / 256) ^ n := by
  rw [pow_succ]; have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 243 / 256) n; linarith

private lemma hasSum_int_geom (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (C : ℝ)
    (hmeas : ∀ n, Measurable (F n))
    (hbound : ∀ n, ∀ t ∈ Ioc (0 : ℝ) 1, |F n t| ≤ C * (243 / 256) ^ n)
    (hsum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => F n t) (f t)) :
    HasSum (fun n => ∫ t in (0 : ℝ)..1, F n t) (∫ t in (0 : ℝ)..1, f t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => C * (243 / 256 : ℝ) ^ n) (fun n => (hmeas n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]; exact hbound n t ht))
    (Filter.Eventually.of_forall (fun t _ =>
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C))
    intervalIntegrable_const ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t h1 ht
  rw [uIoc_of_le zero_le_one] at ht
  exact hsum t ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩

/-! Telescoping -/

private lemma tele_alg (n : ℕ) :
    9 ^ n * (2 * Bt n 0 - 6 * Bt n 1 + 3 * Bt n 2) = -(4 / 3) * (P9 ((n : ℝ) + 1) * tt n) := by
  unfold tt P9
  rw [Bt3, Bt2, Bt1]
  rw [show 3 * ((n : ℝ) + 1) - 1 = 3 * n + 2 by ring, show 3 * ((n : ℝ) + 1) - 2 = 3 * n + 1 by ring]
  have : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 4) ≠ 0 := by positivity
  field_simp
  ring

private lemma bb_int (k : ℕ) : IntervalIntegrable (fun m => zz m ^ k * om9 m) volume 0 1 :=
  ((zz_cont.pow k).mul om9_cont).intervalIntegrable _ _

private lemma tele (n : ℕ) : P9 ((n : ℝ) + 1) * tt n = 3 / 4 * (bb (n + 1) - bb n) := by
  have key : bb n - bb (n + 1) = 9 ^ n * (2 * Bt n 0 - 6 * Bt n 1 + 3 * Bt n 2) := by
    unfold bb
    rw [← intervalIntegral.integral_sub (bb_int _) (bb_int _)]
    rw [intervalIntegral.integral_congr (g := fun m => 9 ^ n *
        (2 * (m ^ (3 * n + 0) * (1 - m) ^ n) - 6 * (m ^ (3 * n + 1) * (1 - m) ^ n)
          + 3 * (m ^ (3 * n + 2) * (1 - m) ^ n))) (fun m _ => ?_)]
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (((ip n 0).const_mul 2).sub ((ip n 1).const_mul 6))
          ((ip n 2).const_mul 3),
        intervalIntegral.integral_sub ((ip n 0).const_mul 2) ((ip n 1).const_mul 6)]
      simp only [intervalIntegral.integral_const_mul, ib]
    · simp only
      have h := om9_gam m
      rw [show zz m ^ n * om9 m - zz m ^ (n + 1) * om9 m = zz m ^ n * (om9 m * (1 - zz m)) by ring,
        h, zz_pow]
      unfold gam
      simp only [add_zero]
      ring
  have := tele_alg n
  linarith

/-! Summation by parts -/

private lemma sbp (b h : ℕ → ℝ) (C : ℝ) (hb : ∀ n, |b n| ≤ C * (243 / 256) ^ n)
    (hh : ∀ n, |h n| ≤ (n : ℝ) + 1) (S : ℝ)
    (hS : HasSum (fun n => b (n + 1) * (h (n + 1) - h n)) S) :
    HasSum (fun n => (b (n + 1) - b n) * h n) (-(b 0 * h 0) - S) := by
  have hr : ‖(243 / 256 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num
  have g1 : Summable (fun n : ℕ => C * ((n : ℝ) ^ 1 * (243 / 256 : ℝ) ^ n) + C * (243 / 256 : ℝ) ^ n) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left C).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)
  have sumS : Summable (fun n => b n * h n) := by
    refine Summable.of_norm_bounded g1 (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hb n
    have h2 := hh n
    have h3 : |b n| * |h n| ≤ (C * (243 / 256) ^ n) * ((n : ℝ) + 1) :=
      mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    rw [pow_one]
    linarith
  have h1 := (hasSum_nat_add_iff' 1).mpr sumS.hasSum
  simp only [Finset.range_one, Finset.sum_singleton] at h1
  have h3 := (h1.sub hS).sub sumS.hasSum
  convert h3 using 1
  · funext n; ring
  · ring

private lemma harm_bd (n : ℕ) : 0 ≤ (harmonic n : ℝ) ∧ (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ]
    push_cast
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    constructor <;> linarith [ih.1, ih.2]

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
  have h0 : ∀ k, 0 ≤ hh k := fun k => by
    unfold hh
    have := harm_le k (k + 1)
    rw [show k + (k + 1) = 2 * k + 1 by ring] at this
    linarith
  have h1 : hh n ≤ 1 := by
    induction n with
    | zero => rw [hh_zero]
    | succ k ih =>
      rw [hh_succ]
      have : 1 / (2 * (k : ℝ) + 3) ≤ 1 / (2 * ((k : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
  rw [abs_le]; constructor <;> linarith [h0 n]

/-! The series -/

private lemma bb_abs (n : ℕ) : |bb n| ≤ 40 * (243 / 256) ^ n := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun m => zz m ^ n * om9 m) (C := 40 * (243 / 256) ^ n) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have h3 := zz_pow_abs ht.1.le ht.2 n
      have h4 := om9_abs ht.1.le ht.2
      nlinarith [abs_nonneg (zz t ^ n), abs_nonneg (om9 t)])
  rw [Real.norm_eq_abs] at this
  simpa [bb] using this

private lemma hasSum_Lb : HasSum (fun n => bb (n + 1) / ((n : ℝ) + 1)) (-IL9) := by
  have key := hasSum_int_geom (fun n t => zz t ^ (n + 1) * om9 t / ((n : ℝ) + 1))
    (fun t => -log (1 - 9 * mu t) * om9 t) 40
    (fun n => ((zz_cont.measurable.pow_const _).mul om9_cont.measurable).div_const _)
    (fun n t ht => by
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
      have h3 := zz_pow_abs ht.1.le ht.2 (n + 1)
      have h4 := om9_abs ht.1.le ht.2
      have h5 : |zz t ^ (n + 1)| * |om9 t| ≤ (243 / 256) ^ (n + 1) * 40 :=
        mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      have h6 := div_le_self (mul_nonneg (abs_nonneg (zz t ^ (n + 1))) (abs_nonneg (om9 t))) h2
      have := r_pow_succ_le n
      nlinarith)
    (fun t ht => by
      obtain ⟨a, b⟩ := zz_bd ht.1.le ht.2.le
      have hz : |zz t| < 1 := by rw [abs_of_nonneg a]; linarith
      have H := (Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_right (om9 t)
      convert H using 1
      · funext n; ring
      · unfold zz; ring)
  unfold IL9
  rw [← intervalIntegral.integral_neg]
  convert key using 1
  · funext n
    unfold bb
    rw [intervalIntegral.integral_div]
  · congr 1; funext t; ring

private lemma hasSum_A9 : HasSum (fun n => bb n / (2 * (n : ℝ) + 1)) IA9 := by
  have key := hasSum_int_geom (fun n t => zz t ^ n * om9 t / (2 * (n : ℝ) + 1))
    (fun t => log ((1 + √(zz t)) / (1 - √(zz t))) / (2 * √(zz t)) * om9 t) 40
    (fun n => ((zz_cont.measurable.pow_const _).mul om9_cont.measurable).div_const _)
    (fun n t ht => by
      have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * (n : ℝ) + 1)]
      have h3 := zz_pow_abs ht.1.le ht.2 n
      have h4 := om9_abs ht.1.le ht.2
      have h5 : |zz t ^ n| * |om9 t| ≤ (243 / 256) ^ n * 40 :=
        mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      have h6 := div_le_self (mul_nonneg (abs_nonneg (zz t ^ n)) (abs_nonneg (om9 t))) h2
      nlinarith)
    (fun t ht => by
      obtain ⟨a, b⟩ := zz_bd ht.1.le ht.2.le
      have hpos : 0 < zz t := by
        unfold zz mu; have := pow_pos ht.1 3; have : 0 < 1 - t := by linarith [ht.2]
        positivity
      have hx0 : 0 < √(zz t) := Real.sqrt_pos.mpr hpos
      have hx2 : √(zz t) ^ 2 = zz t := Real.sq_sqrt hpos.le
      have hx1 : √(zz t) < 1 := by nlinarith
      have hx : |√(zz t)| < 1 := by rw [abs_of_pos hx0]; exact hx1
      have H := (Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_right (om9 t / (2 * √(zz t)))
      convert H using 1
      · funext n
        rw [pow_succ, pow_mul, hx2]
        have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      · rw [Real.log_div (by linarith) (by linarith)]
        field_simp)
  unfold IA9
  convert key using 1
  funext n
  unfold bb
  rw [intervalIntegral.integral_div]
  rfl

private lemma hasSum_HA :
    HasSum (fun n : ℕ => P9 ((n : ℝ) + 1) * tt n * (harmonic n : ℝ)) (3 / 4 * IL9) := by
  have S := sbp bb (fun n => (harmonic n : ℝ)) 40 bb_abs
    (fun n => by
      obtain ⟨a, b⟩ := harm_bd n
      rw [abs_of_nonneg a]; linarith) (-IL9)
    (by
      convert hasSum_Lb using 1
      funext n
      simp only [harmonic_succ]
      push_cast
      field_simp
      ring)
  convert S.mul_left (3 / 4) using 1
  · funext n; rw [tele]; ring
  · simp

private lemma hasSum_HB :
    HasSum (fun n : ℕ => P9 ((n : ℝ) + 1) * tt n * hh n) (3 / 4 * (-IA9 - IL9 / 2)) := by
  have hA' : HasSum (fun n => bb (n + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) (IA9 - bb 0) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_A9
    simpa using this
  have S := sbp bb hh 40 bb_abs
    (fun n => by have := hh_abs n; have := Nat.cast_nonneg (α := ℝ) n; linarith)
    ((IA9 - bb 0) - (-IL9) / 2)
    (by
      convert hA'.sub (hasSum_Lb.div_const 2) using 1
      funext n
      rw [hh_succ]
      push_cast
      have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring)
  convert S.mul_left (3 / 4) using 1
  · funext n; rw [tele]; ring
  · rw [hh_zero]; ring

/-! The `H_{4k-1}` series (no summation by parts) -/

private lemma C_alg (n : ℕ) :
    3 / 4 * 9 ^ n * (2 * (-(Bt n 0) * ((harmonic (4 * n + 0 + 1) : ℝ) - (harmonic n : ℝ)))
      - 6 * (-(Bt n 1) * ((harmonic (4 * n + 1 + 1) : ℝ) - (harmonic n : ℝ)))
      + 3 * (-(Bt n 2) * ((harmonic (4 * n + 2 + 1) : ℝ) - (harmonic n : ℝ))))
    = P9 ((n : ℝ) + 1) * tt n * hc n + (6 - 2 * ((n : ℝ) + 1)) * tt n := by
  unfold hc tt P9
  rw [show 4 * n + 3 = (4 * n + 0 + 1) + 1 + 1 by ring, show 4 * n + 2 + 1 = (4 * n + 0 + 1) + 1 + 1 by ring,
    show 4 * n + 1 + 1 = (4 * n + 0 + 1) + 1 by ring]
  simp only [harmonic_succ]
  push_cast
  rw [Bt3, Bt2, Bt1]
  rw [show 3 * ((n : ℝ) + 1) - 1 = 3 * n + 2 by ring, show 3 * ((n : ℝ) + 1) - 2 = 3 * n + 1 by ring]
  have : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 4) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 0 + 1 + 1) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 0 + 1 + 1 + 1) ≠ 0 := by positivity
  field_simp
  ring

private noncomputable def FC (n : ℕ) (t : ℝ) : ℝ := 3 / 4 * zz (1 - t) ^ n * gam (1 - t) * log t

private lemma intFC (n : ℕ) : ∫ t in (0 : ℝ)..1, FC n t
    = P9 ((n : ℝ) + 1) * tt n * hc n + (6 - 2 * ((n : ℝ) + 1)) * tt n := by
  rw [← C_alg]
  rw [intervalIntegral.integral_congr (g := fun t => 3 / 4 * 9 ^ n *
      (2 * (t ^ n * (1 - t) ^ (3 * n + 0) * log t) - 6 * (t ^ n * (1 - t) ^ (3 * n + 1) * log t)
        + 3 * (t ^ n * (1 - t) ^ (3 * n + 2) * log t))) (fun t _ => ?_)]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((ipl n 0).const_mul 2).sub ((ipl n 1).const_mul 6))
        ((ipl n 2).const_mul 3),
      intervalIntegral.integral_sub ((ipl n 0).const_mul 2) ((ipl n 1).const_mul 6)]
    simp only [intervalIntegral.integral_const_mul, ibl]
  · simp only
    unfold FC
    rw [zz_pow, sub_sub_cancel]
    unfold gam
    simp only [add_zero]
    ring

private lemma hasSum_HC :
    HasSum (fun n : ℕ => P9 ((n : ℝ) + 1) * tt n * hc n + (6 - 2 * ((n : ℝ) + 1)) * tt n)
      (3 / 4 * IM9) := by
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := FC) (f := fun t => 3 / 4 * (log t * om9 (1 - t)))
    (fun (n : ℕ) (t : ℝ) => (243 / 256 : ℝ) ^ n * (2 * ‖log t‖))
    (fun n => by
      have hm : Measurable (FC n) := by
        unfold FC
        have hz := zz_cont
        have hc : Continuous fun t : ℝ => 3 / 4 * zz (1 - t) ^ n * gam (1 - t) := by
          unfold gam; fun_prop
        exact hc.measurable.mul Real.measurable_log
      exact hm.aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      obtain ⟨t0, t1⟩ := ht
      have hu0 : 0 ≤ 1 - t := by linarith
      have hu1 : 1 - t ≤ 1 := by linarith
      have h3 := zz_pow_abs hu0 hu1 n
      have h4 := gam_abs hu0 hu1
      unfold FC
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Real.norm_eq_abs,
        show |(3 / 4 : ℝ)| = 3 / 4 by norm_num]
      have h5 : |zz (1 - t) ^ n| * |gam (1 - t)| ≤ (243 / 256) ^ n * 2 :=
        mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      have hl : 0 ≤ |log t| := abs_nonneg _
      have h6 : 3 / 4 * |zz (1 - t) ^ n| * |gam (1 - t)| ≤ (243 / 256) ^ n * 2 := by
        nlinarith [abs_nonneg (zz (1 - t) ^ n), abs_nonneg (gam (1 - t))]
      nlinarith))
    (Filter.Eventually.of_forall (fun t _ =>
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _))
    (by
      simp_rw [tsum_mul_right]
      exact ((intervalIntegral.intervalIntegrable_log'.norm.const_mul 2).const_mul _))
    (Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      have hu0 : 0 ≤ 1 - t := by linarith [ht.2]
      have hu1 : 1 - t ≤ 1 := by linarith [ht.1]
      obtain ⟨a, b⟩ := zz_bd hu0 hu1
      have hz : |zz (1 - t)| < 1 := by rw [abs_of_nonneg a]; linarith
      have H := (hasSum_geometric_of_abs_lt_one hz).mul_left (3 / 4 * gam (1 - t) * log t)
      convert H using 1
      · funext n; unfold FC; ring
      · have h := om9_gam (1 - t)
        have hd : 1 - zz (1 - t) ≠ 0 := by linarith
        rw [← h]
        field_simp))
  simp only [intFC] at key
  convert key using 1
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun m => log (1 - m) * om9 m) 1
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  unfold IM9
  rw [← h]

/-! The `J` series -/

private lemma J_alg (n : ℕ) :
    9 ^ n * (18 * Bt n 0 - 24 * Bt n 1) / 16 = (4 * ((n : ℝ) + 1) - 1) * tt n := by
  unfold tt
  rw [Bt3, Bt2, Bt1]
  rw [show 3 * ((n : ℝ) + 1) - 1 = 3 * n + 2 by ring, show 3 * ((n : ℝ) + 1) - 2 = 3 * n + 1 by ring]
  have : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have : (4 * (n : ℝ) + 4) ≠ 0 := by positivity
  field_simp
  ring

private lemma hasSum_HJ : HasSum (fun n : ℕ => (4 * ((n : ℝ) + 1) - 1) * tt n) (3 / 8 * IJ9) := by
  have key := hasSum_int_geom (fun n t => zz t ^ n * ((18 - 24 * t) / 16))
    (fun t => 3 / 8 * ((3 - 4 * t) / (1 - 9 * mu t))) 2
    (fun n => (zz_cont.measurable.pow_const _).mul (by fun_prop))
    (fun n t ht => by
      have h3 := zz_pow_abs ht.1.le ht.2 n
      have h4 : |(18 - 24 * t) / 16| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      rw [abs_mul]
      have := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      linarith)
    (fun t ht => by
      obtain ⟨a, b⟩ := zz_bd ht.1.le ht.2.le
      have hz : |zz t| < 1 := by rw [abs_of_nonneg a]; linarith
      have H := (hasSum_geometric_of_abs_lt_one hz).mul_right ((18 - 24 * t) / 16)
      convert H using 1
      have hd : 1 - zz t ≠ 0 := by linarith
      have hd' : 1 - 9 * mu t ≠ 0 := hd
      field_simp
      unfold zz
      ring)
  rw [intervalIntegral.integral_const_mul] at key
  unfold IJ9
  convert key using 1
  funext n
  rw [← J_alg]
  rw [intervalIntegral.integral_congr (g := fun t => 9 ^ n * (18 / 16 * (t ^ (3 * n + 0) * (1 - t) ^ n)
      - 24 / 16 * (t ^ (3 * n + 1) * (1 - t) ^ n))) (fun t _ => ?_)]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((ip n 0).const_mul _) ((ip n 1).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, ib]
    ring
  · simp only
    rw [zz_pow]
    simp only [add_zero]
    ring

/-- Piece R (series to integrals). -/
theorem piece419R :
    HasSum term421 ((-27 / 4 * (3 * IA9 + 5 / 2 * IL9) + 81 / 2 * IJ9) / 9) ∧
    HasSum term422 ((54 * IM9 + 243 / 4 * IA9 + 189 / 8 * IL9 - 243 / 2 * IJ9) / 9) := by
  constructor
  · have H := ((hasSum_HB.mul_left 3).sub hasSum_HA).add (hasSum_HJ.mul_left 12)
    convert H using 1
    · funext n
      rw [term_eq421]
      ring
    · ring
  · have H := (((hasSum_HC.mul_left 8).sub (hasSum_HB.mul_left 9)).sub hasSum_HA).sub
      (hasSum_HJ.mul_left 36)
    convert H using 1
    · funext n
      rw [term_eq422]
      ring
    · ring

end Sun423
