/-
The family `S(T) = 3 Li₂(1/T)` at `T = 2` (`c = T(1−T)³ = −2`):

  S_A = ∑_{k ≥ 1} [ −(77k²−53k+10)(H_{4k−1} − H_{k−1}) + (187k−59)/4 + 3/(2k) ]
                    / ( k(3k−1)(3k−2)(−2)^k C(4k,k) )  =  π²/4 − (3/2) log² 2.

Same proof as Conjecture 4.23 (`Main.lean`) with weight
`a(t) = α₂(1−t) = −6 + 6(1−t) − 6(1−t)² + 3(1−t)³` and pointwise sum `3 log t / (2 − t)`.
-/
module

public import Sun423.Main
public import Sun423.LogTwo

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- `P(k) = 77k² − 53k + 10`. -/
noncomputable def PA (k : ℝ) : ℝ := 77 * k ^ 2 - 53 * k + 10

/-- `Q₂(k) = (187k − 59)/4 + 3/(2k)`. -/
noncomputable def QA (k : ℝ) : ℝ := (187 * k - 59) / 4 + 3 / (2 * k)

/-- Summand of `S_A`, indexed by `n`, standing for `k = n + 1`
(so `H_{4k−1} = H_{4n+3}`, `H_{k−1} = H_n`). -/
noncomputable def termA (n : ℕ) : ℝ :=
  (-PA ((n : ℝ) + 1) * ((harmonic (4 * n + 3) : ℝ) - (harmonic n : ℝ)) + QA ((n : ℝ) + 1))
    / (((n : ℝ) + 1) * (3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2) * (-2 : ℝ) ^ (n + 1)
        * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ))

theorem termA_eq (n : ℕ) :
    termA n = (-1 / 2) ^ (n + 1) * (n.factorial : ℝ) * ((3 * n + 3).factorial : ℝ)
        / ((4 * n + 4).factorial : ℝ)
        * (-PA ((n : ℝ) + 1) * ((harmonic (4 * n + 3) : ℝ) - (harmonic n : ℝ)) + QA ((n : ℝ) + 1))
        / ((3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2)) := by
  unfold termA
  rw [Nat.cast_choose ℝ (by omega : n + 1 ≤ 4 * (n + 1))]
  rw [show 4 * (n + 1) - (n + 1) = 3 * n + 3 by omega, show 4 * (n + 1) = 4 * n + 4 by ring,
    Nat.factorial_succ n]
  push_cast
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hf1 : ((4 * n + 4).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((3 * n + 3).factorial : ℝ) ≠ 0 := by positivity
  have hf3 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((-2 : ℝ)) ^ (n + 1) ≠ 0 := by positivity
  have e1 : 3 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith
  have e2 : 3 * ((n : ℝ) + 1) - 2 ≠ 0 := by linarith
  have e : ((-1 / 2 : ℝ)) ^ (n + 1) = 1 / (-2) ^ (n + 1) := by
    rw [show (-1 / 2 : ℝ) = 1 / (-2) by norm_num, one_div_pow]
  rw [e]
  field_simp

/-- The function series for `T = 2`. -/
noncomputable def F2 (n : ℕ) (t : ℝ) : ℝ :=
  (-1 / 2) ^ (n + 1)
    * ((-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (t ^ n * (1 - t) ^ (3 * n)) * log t)

private lemma ii2 (m n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ m * (1 - t) ^ n * log t) volume 0 1 :=
  intervalIntegrable_cont_mul_log (f := fun t : ℝ => t ^ m * (1 - t) ^ n) (by fun_prop)

/-- Termwise integral: `∫₀¹ F2 n = − termA n`. -/
theorem integral_F2 (n : ℕ) : ∫ t in (0 : ℝ)..1, F2 n t = -termA n := by
  have hF : ∀ t : ℝ, F2 n t = (-1 / 2) ^ (n + 1)
      * ((-6) * (t ^ n * (1 - t) ^ (3 * n) * log t) + 6 * (t ^ n * (1 - t) ^ (3 * n + 1) * log t)
        + (-6) * (t ^ n * (1 - t) ^ (3 * n + 2) * log t)
        + 3 * (t ^ n * (1 - t) ^ (3 * n + 3) * log t)) := by
    intro t; unfold F2; ring
  simp_rw [hF]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((((ii2 n (3 * n)).const_mul (-6)).add ((ii2 n (3 * n + 1)).const_mul 6)).add
        ((ii2 n (3 * n + 2)).const_mul (-6))) ((ii2 n (3 * n + 3)).const_mul 3),
    intervalIntegral.integral_add
      (((ii2 n (3 * n)).const_mul (-6)).add ((ii2 n (3 * n + 1)).const_mul 6))
      ((ii2 n (3 * n + 2)).const_mul (-6)),
    intervalIntegral.integral_add ((ii2 n (3 * n)).const_mul (-6)) ((ii2 n (3 * n + 1)).const_mul 6)]
  simp only [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow_mul_log]
  rw [termA_eq]
  unfold PA QA
  rw [show n + 3 * n + 1 = 4 * n + 1 by ring, show n + (3 * n + 1) + 1 = 4 * n + 1 + 1 by ring,
    show n + (3 * n + 2) + 1 = 4 * n + 1 + 1 + 1 by ring,
    show n + (3 * n + 3) + 1 = 4 * n + 1 + 1 + 1 + 1 by ring,
    show 4 * n + 4 = 4 * n + 1 + 1 + 1 + 1 by ring,
    show 4 * n + 3 = 4 * n + 1 + 1 + 1 by ring,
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
theorem hasSum_F2 {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    HasSum (fun n : ℕ => F2 n t) (3 * (log t / (2 - t))) := by
  have hw0 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith) 3
  have hw1 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h3 : 0 ≤ t * (1 - t) ^ 3 := mul_nonneg h0.le hw0
  have h2 : t * (1 - t) ^ 3 ≤ 1 := by nlinarith
  have hr : |(-1 / 2 : ℝ) * (t * (1 - t) ^ 3)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have H := (hasSum_geometric_of_abs_lt_one hr).mul_left
    ((-1 / 2) * ((-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * log t))
  convert H using 1
  · funext n
    unfold F2
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  · have hE : (2 + t * (1 - t) ^ 3) ≠ 0 := by linarith
    have ht2 : (2 - t) ≠ 0 := by linarith
    have key : (-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (2 - t)
        + 3 * (2 + t * (1 - t) ^ 3) = 0 := by ring
    rw [show (1 - (-1 / 2 : ℝ) * (t * (1 - t) ^ 3)) = (2 + t * (1 - t) ^ 3) / 2 by ring, inv_div,
      ← sub_eq_zero]
    have : 3 * (log t / (2 - t))
          - -1 / 2 * ((-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * log t)
            * (2 / (2 + t * (1 - t) ^ 3))
        = log t * ((-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3) * (2 - t)
            + 3 * (2 + t * (1 - t) ^ 3)) / ((2 + t * (1 - t) ^ 3) * (2 - t)) := by
      field_simp
      ring
    rw [this, key, mul_zero, zero_div]

/-- **The family `S(T) = 3 Li₂(1/T)` at `T = 2`**:
`∑_{k≥1} [−(77k²−53k+10)(H_{4k−1}−H_{k−1}) + (187k−59)/4 + 3/(2k)] / (k(3k−1)(3k−2)(−2)^k C(4k,k))
  = π²/4 − (3/2) log² 2`. -/
theorem family_two : HasSum termA (π ^ 2 / 4 - 3 / 2 * log 2 ^ 2) := by
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := F2) (f := fun t => 3 * (log t / (2 - t)))
    (fun (n : ℕ) (t : ℝ) => (1 / 2 : ℝ) ^ (n + 1) * (21 * ‖log t‖))
    (fun n => by
      have hm : Measurable (F2 n) := by
        unfold F2
        exact ((((by fun_prop : Continuous fun t : ℝ =>
          (-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3)
            * (t ^ n * (1 - t) ^ (3 * n))).measurable).mul Real.measurable_log).const_mul _)
      exact hm.aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      obtain ⟨t0, t1⟩ := ht
      have hu0 : 0 ≤ 1 - t := by linarith
      have hu1 : 1 - t ≤ 1 := by linarith
      have p2 : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
      have p3 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
      have p2' : 0 ≤ (1 - t) ^ 2 := pow_nonneg hu0 2
      have p3' : 0 ≤ (1 - t) ^ 3 := pow_nonneg hu0 3
      have ha : |-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3| ≤ 21 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hp0 : 0 ≤ t ^ n * (1 - t) ^ (3 * n) := mul_nonneg (pow_nonneg t0.le n) (pow_nonneg hu0 _)
      have hp1 : t ^ n * (1 - t) ^ (3 * n) ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ t0.le t1) (pow_nonneg hu0 _) (pow_le_one₀ hu0 hu1)
      unfold F2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hp0,
        show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, Real.norm_eq_abs]
      have hx : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hl : 0 ≤ |log t| := abs_nonneg _
      have : |-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3| * (t ^ n * (1 - t) ^ (3 * n))
          ≤ 21 := by
        nlinarith [abs_nonneg (-6 + 6 * (1 - t) - 6 * (1 - t) ^ 2 + 3 * (1 - t) ^ 3)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hl) hx))
    (Filter.Eventually.of_forall (fun t _ => by
      have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((summable_nat_add_iff 1).mpr hg).mul_right _))
    (by
      simp_rw [tsum_mul_right]
      exact ((intervalIntegral.intervalIntegrable_log'.norm.const_mul 21).const_mul _))
    (Filter.Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hasSum_F2 ht.1 ht.2))
  simp only [integral_F2] at key
  rw [intervalIntegral.integral_const_mul, integral_log_div_two_sub] at key
  have key2 := key.neg
  simp only [neg_neg] at key2
  convert key2 using 1
  ring

end Sun423
