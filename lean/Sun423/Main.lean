/-
Sun's Conjecture 4.23 (Z.-W. Sun, arXiv:2307.03086, eq. (4.25)):

  ∑_{k ≥ 1} [ (415k² − 343k + 62)(H_{4k−1} − H_{k−1}) − (581k² − 229k − 6)/(4k) ]
              / ( k(3k−1)(3k−2)(−8)^k C(4k,k) )  =  −π²/4.

Proof.  For `k = n + 1` put
  `F n t = (−1/8)^k · a(t) · t^(k−1) (1−t)^(3k−3) · log t`,
  `a(t) = 12 + 6(1−t) + 3(1−t)² + 3(1−t)³`.
* `∫₀¹ F n = − sunTerm k`  (log-Beta integrals at integer arguments + a rational identity);
* `∑_n F n t = −3 log t / (1 + t)`  (geometric series, since `a(t)(1+t) = 3(8 + t(1−t)³)`);
* sum and integral may be interchanged (dominated convergence, majorant `24·8^{-k}·|log t|`);
* `∫₀¹ log t/(1+t) dt = −π²/12`.
-/
module

public import Sun423.Finite
public import Sun423.Integrals
public import Sun423.Zeta

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- The function series whose termwise integrals are (minus) Sun's summands. -/
noncomputable def F (n : ℕ) (t : ℝ) : ℝ :=
  (-1 / 8) ^ (n + 1)
    * ((12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (t ^ n * (1 - t) ^ (3 * n)) * log t)

private lemma ii (m n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ m * (1 - t) ^ n * log t) volume 0 1 :=
  intervalIntegrable_cont_mul_log (f := fun t : ℝ => t ^ m * (1 - t) ^ n) (by fun_prop)

/-- Termwise integral: `∫₀¹ F n = − sunTerm (n+1)`. -/
theorem integral_F (n : ℕ) : ∫ t in (0 : ℝ)..1, F n t = -sunTerm (n + 1) := by
  have hF : ∀ t : ℝ, F n t = (-1 / 8) ^ (n + 1)
      * (12 * (t ^ n * (1 - t) ^ (3 * n) * log t) + 6 * (t ^ n * (1 - t) ^ (3 * n + 1) * log t)
        + 3 * (t ^ n * (1 - t) ^ (3 * n + 2) * log t) + 3 * (t ^ n * (1 - t) ^ (3 * n + 3) * log t)) := by
    intro t; unfold F; ring
  simp_rw [hF]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((((ii n (3 * n)).const_mul 12).add ((ii n (3 * n + 1)).const_mul 6)).add
        ((ii n (3 * n + 2)).const_mul 3)) ((ii n (3 * n + 3)).const_mul 3),
    intervalIntegral.integral_add
      (((ii n (3 * n)).const_mul 12).add ((ii n (3 * n + 1)).const_mul 6))
      ((ii n (3 * n + 2)).const_mul 3),
    intervalIntegral.integral_add ((ii n (3 * n)).const_mul 12) ((ii n (3 * n + 1)).const_mul 6)]
  simp only [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow_mul_log]
  rw [sunTerm_succ]
  unfold b h
  rw [show n + 3 * n + 1 = 4 * n + 1 by ring, show n + (3 * n + 1) + 1 = 4 * n + 1 + 1 by ring,
    show n + (3 * n + 2) + 1 = 4 * n + 1 + 1 + 1 by ring,
    show n + (3 * n + 3) + 1 = 4 * n + 1 + 1 + 1 + 1 by ring,
    show 4 * n + 4 = 4 * n + 1 + 1 + 1 + 1 by ring,
    show 3 * n + 3 = 3 * n + 1 + 1 + 1 by ring, show 3 * n + 2 = 3 * n + 1 + 1 by ring]
  simp only [Nat.factorial_succ, harmonic_succ]
  push_cast
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hf1 : ((4 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((3 * n).factorial : ℝ) ≠ 0 := by positivity
  have e1 : 3 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith
  have e2 : 3 * ((n : ℝ) + 1) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Pointwise sum of the function series on `(0,1]`. -/
theorem hasSum_F {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    HasSum (fun n : ℕ => F n t) (-3 * (log t / (1 + t))) := by
  have hw0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith) 3
  have hw1 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h3 : 0 ≤ t * (1 - t) ^ 3 := mul_nonneg h0.le hw0
  have h2 : t * (1 - t) ^ 3 ≤ 1 := by nlinarith
  have hr : |(-1 / 8 : ℝ) * (t * (1 - t) ^ 3)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have H := (hasSum_geometric_of_abs_lt_one hr).mul_left
    ((-1 / 8) * ((12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * log t))
  convert H using 1
  · funext n
    unfold F
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  · have hE : (8 + t * (1 - t) ^ 3) ≠ 0 := by linarith
    have ht1 : (1 + t) ≠ 0 := by linarith
    have key : (12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (1 + t)
        = 3 * (8 + t * (1 - t) ^ 3) := by ring
    rw [show (1 - (-1 / 8 : ℝ) * (t * (1 - t) ^ 3)) = (8 + t * (1 - t) ^ 3) / 8 by ring, inv_div]
    rw [eq_comm, ← sub_eq_zero]
    have : -1 / 8 * ((12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * log t)
          * (8 / (8 + t * (1 - t) ^ 3)) - -3 * (log t / (1 + t))
        = -log t * ((12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (1 + t)
            - 3 * (8 + t * (1 - t) ^ 3)) / ((8 + t * (1 - t) ^ 3) * (1 + t)) := by
      field_simp
      ring
    rw [this, key, sub_self, mul_zero, zero_div]

/-- **Sun's Conjecture 4.23.**
`∑_{k ≥ 1} [(415k²−343k+62)(H_{4k−1}−H_{k−1}) − (581k²−229k−6)/(4k)] / (k(3k−1)(3k−2)(−8)^k C(4k,k)) = −π²/4`,
the sum being indexed by `k = n + 1`, `n = 0, 1, 2, …`. -/
theorem sun_conjecture_4_23 : HasSum (fun n : ℕ => sunTerm (n + 1)) (-(π ^ 2) / 4) := by
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := F) (f := fun t => -3 * (log t / (1 + t)))
    (fun (n : ℕ) (t : ℝ) => (1 / 8 : ℝ) ^ (n + 1) * (24 * ‖log t‖))
    (fun n => by
      have hm : Measurable (F n) := by
        unfold F
        exact ((((by fun_prop : Continuous fun t : ℝ =>
          (12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (t ^ n * (1 - t) ^ (3 * n))).measurable).mul
          Real.measurable_log).const_mul _)
      exact hm.aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      obtain ⟨t0, t1⟩ := ht
      have hu0 : 0 ≤ 1 - t := by linarith
      have hu1 : 1 - t ≤ 1 := by linarith
      have ha0 : 0 ≤ 12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3 := by positivity
      have ha1 : 12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3 ≤ 24 := by
        have p2 : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
        have p3 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
        linarith
      have hp0 : 0 ≤ t ^ n * (1 - t) ^ (3 * n) := mul_nonneg (pow_nonneg t0.le n) (pow_nonneg hu0 _)
      have hp1 : t ^ n * (1 - t) ^ (3 * n) ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ t0.le t1) (pow_nonneg hu0 _) (pow_le_one₀ hu0 hu1)
      unfold F
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg ha0, abs_of_nonneg hp0,
        show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num, Real.norm_eq_abs]
      have hx : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (n + 1) := by positivity
      have hl : 0 ≤ |log t| := abs_nonneg _
      have : (12 + 6 * (1 - t) + 3 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (t ^ n * (1 - t) ^ (3 * n)) ≤ 24 := by
        nlinarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hl) hx))
    (Filter.Eventually.of_forall (fun t _ => by
      have hg : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((summable_nat_add_iff 1).mpr hg).mul_right _))
    (by
      simp_rw [tsum_mul_right]
      exact ((intervalIntegral.intervalIntegrable_log'.norm.const_mul 24).const_mul _))
    (Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hasSum_F ht.1 ht.2))
  simp only [integral_F] at key
  rw [intervalIntegral.integral_const_mul, integral_log_div_one_add] at key
  have key2 := key.neg
  simp only [neg_neg] at key2
  convert key2 using 1
  ring

/-- The same statement as an equality of an infinite sum (`tsum`). -/
theorem sun_conjecture_4_23_tsum : ∑' n : ℕ, sunTerm (n + 1) = -(π ^ 2) / 4 :=
  sun_conjecture_4_23.tsum_eq


/-- **Sun's Conjecture 4.23**, stated with no natural-number subtraction:
the summation index `k = 0, 1, 2, …` stands for Sun's `k + 1 = 1, 2, 3, …`, so
`H_{4(k+1)−1} = H_{4k+3}` and `H_{(k+1)−1} = H_k`. -/
theorem sun_conjecture_4_23_explicit :
    HasSum (fun k : ℕ =>
      ((415 * ((k : ℝ) + 1) ^ 2 - 343 * ((k : ℝ) + 1) + 62)
          * ((harmonic (4 * k + 3) : ℝ) - (harmonic k : ℝ))
        - (581 * ((k : ℝ) + 1) ^ 2 - 229 * ((k : ℝ) + 1) - 6) / (4 * ((k : ℝ) + 1)))
      / (((k : ℝ) + 1) * (3 * ((k : ℝ) + 1) - 1) * (3 * ((k : ℝ) + 1) - 2) * (-8 : ℝ) ^ (k + 1)
          * (Nat.choose (4 * (k + 1)) (k + 1) : ℝ)))
      (-(π ^ 2) / 4) := by
  convert sun_conjecture_4_23 using 2 with k
  unfold sunTerm
  rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega, show k + 1 - 1 = k by omega]
  push_cast
  ring

end Sun423
