/-
Part (c): the finite, purely algebraic telescoping identity.

For every `N`,
  ∑_{k=1}^{N} sunTerm k = ∑_{k=1}^{N} b_k (R1(k) h_k + R0(k)) − Tail(N+1) − 10017/400,
where `b_k = (−1/8)^k (k−1)!(3k)!/(4k)! = 1/(k (−8)^k C(4k,k))`, `h_k = H_{4k} − H_{k−1}`.
-/
module

public import Sun423.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Sun423
open Finset

/-- The rational-function (Gosper) certificate: with `b' = r₀(k) b` and `h' = h + δ(k)`
(the recurrences of `b_k` and `h_k`), the summand equals the reduced summand minus a
telescoping difference.  `b`, `h` are free variables here: this is a pure identity of
rational functions in `k`. -/
theorem gosper_certificate (k b h : ℝ) (hk : 1 ≤ k) :
    b * ((415 * k ^ 2 - 343 * k + 62) * (h - 1 / (4 * k)) - (581 * k ^ 2 - 229 * k - 6) / (4 * k))
        / ((3 * k - 1) * (3 * k - 2))
      = b * (R1 k * h + R0 k)
        - ((-3 * k * (3 * k + 1) * (3 * k + 2) / (64 * (2 * k + 1) * (4 * k + 1) * (4 * k + 3)) * b)
              * (alpha (k + 1) + beta (k + 1)
                  * (h + (1 / (4 * k + 1) + 1 / (4 * k + 2) + 1 / (4 * k + 3) + 1 / (4 * k + 4) - 1 / k)))
            - b * (alpha k + beta k * h)) := by
  have h0 : k ≠ 0 := by positivity
  have h1 : 3 * k - 1 ≠ 0 := by linarith
  have h2 : 3 * k - 2 ≠ 0 := by linarith
  have h3 : 3 * (k + 1) - 1 ≠ 0 := by linarith
  have h4 : 3 * (k + 1) - 2 ≠ 0 := by linarith
  have h5 : 2 * k + 1 ≠ 0 := by positivity
  have h6 : 4 * k + 1 ≠ 0 := by positivity
  have h7 : 4 * k + 2 ≠ 0 := by positivity
  have h8 : 4 * k + 3 ≠ 0 := by positivity
  have h9 : 4 * k + 4 ≠ 0 := by positivity
  have h10 : k + 1 ≠ 0 := by positivity
  have h1' : k * 3 - 1 ≠ 0 := by linarith
  have h2' : k * 3 - 2 ≠ 0 := by linarith
  unfold R1 R0 alpha beta
  field_simp
  ring

/-- Recurrence `b_{k+1} = r₀(k) b_k`. -/
theorem b_succ (n : ℕ) :
    b (n + 1) = -3 * ((n : ℝ) + 1) * (3 * ((n : ℝ) + 1) + 1) * (3 * ((n : ℝ) + 1) + 2)
        / (64 * (2 * ((n : ℝ) + 1) + 1) * (4 * ((n : ℝ) + 1) + 1) * (4 * ((n : ℝ) + 1) + 3)) * b n := by
  unfold b
  have e1 : (3 * (n + 1) + 3).factorial
      = (3 * n + 6) * (3 * n + 5) * (3 * n + 4) * (3 * n + 3).factorial := by
    rw [show 3 * (n + 1) + 3 = (3 * n + 3) + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; ring
  have e2 : (4 * (n + 1) + 4).factorial
      = (4 * n + 8) * (4 * n + 7) * (4 * n + 6) * (4 * n + 5) * (4 * n + 4).factorial := by
    rw [show 4 * (n + 1) + 4 = (4 * n + 4) + 1 + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; ring
  rw [e1, e2, Nat.factorial_succ]
  push_cast
  have hf : ((4 * n + 4).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Recurrence `h_{k+1} = h_k + 1/(4k+1) + 1/(4k+2) + 1/(4k+3) + 1/(4k+4) − 1/k`. -/
theorem h_succ (n : ℕ) :
    h (n + 1) = h n + (1 / (4 * ((n : ℝ) + 1) + 1) + 1 / (4 * ((n : ℝ) + 1) + 2)
        + 1 / (4 * ((n : ℝ) + 1) + 3) + 1 / (4 * ((n : ℝ) + 1) + 4) - 1 / ((n : ℝ) + 1)) := by
  unfold h
  rw [show 4 * (n + 1) + 4 = (4 * n + 4) + 1 + 1 + 1 + 1 by ring]
  simp only [harmonic_succ]
  push_cast
  field_simp
  ring

/-- `1/(k (−8)^k C(4k,k)) = b_k`  (the Beta-integral value `x^k B(k, 3k+1)` as a factorial ratio). -/
theorem b_eq (n : ℕ) :
    b n = 1 / (((n : ℝ) + 1) * (-8) ^ (n + 1) * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ)) := by
  unfold b
  rw [Nat.cast_choose ℝ (by omega : n + 1 ≤ 4 * (n + 1))]
  rw [show 4 * (n + 1) - (n + 1) = 3 * n + 3 by omega, show 4 * (n + 1) = 4 * n + 4 by ring,
    Nat.factorial_succ]
  push_cast
  have hf1 : ((4 * n + 4).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((3 * n + 3).factorial : ℝ) ≠ 0 := by positivity
  have hf3 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h8 : ((-8 : ℝ)) ^ (n + 1) ≠ 0 := by positivity
  have e : ((-1 / 8 : ℝ)) ^ (n + 1) = 1 / (-8) ^ (n + 1) := by
    rw [show (-1 / 8 : ℝ) = 1 / (-8) by norm_num, one_div_pow]
  rw [e]
  field_simp
  push_cast [Nat.factorial_succ]
  ring

/-- The summand in terms of `b` and `h`. -/
theorem sunTerm_succ (n : ℕ) :
    sunTerm (n + 1) = b n * ((415 * ((n : ℝ) + 1) ^ 2 - 343 * ((n : ℝ) + 1) + 62)
          * (h n - 1 / (4 * ((n : ℝ) + 1)))
          - (581 * ((n : ℝ) + 1) ^ 2 - 229 * ((n : ℝ) + 1) - 6) / (4 * ((n : ℝ) + 1)))
        / ((3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2)) := by
  rw [b_eq]
  unfold sunTerm h
  rw [show 4 * (n + 1) - 1 = 4 * n + 3 by omega, show n + 1 - 1 = n by omega,
    show 4 * n + 4 = (4 * n + 3) + 1 by ring, harmonic_succ (4 * n + 3)]
  push_cast
  have hc : (Nat.choose (4 * (n + 1)) (n + 1) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (by omega : n + 1 ≤ 4 * (n + 1))
    positivity
  have h8 : ((-8 : ℝ)) ^ (n + 1) ≠ 0 := by positivity
  have h0 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : 3 * ((n : ℝ) + 1) - 1 ≠ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h2 : 3 * ((n : ℝ) + 1) - 2 ≠ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h3 : (4 * (n : ℝ) + 3 + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- One step of the telescoping: `sunTerm k = red k − (Tail(k+1) − Tail(k))`. -/
theorem sunTerm_eq_red_sub (n : ℕ) : sunTerm (n + 1) = red n - (tail (n + 1) - tail n) := by
  have hk : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  rw [sunTerm_succ, gosper_certificate _ (b n) (h n) hk]
  unfold red tail
  rw [b_succ, h_succ]
  push_cast
  ring

/-- `Tail(1) = −10017/400`. -/
theorem tail_zero : tail 0 = -10017 / 400 := by
  unfold tail b h alpha beta
  simp [harmonic, Finset.sum_range_succ, Nat.factorial]
  norm_num

/-- **Finite telescoped identity** (pure algebra, no analysis):
`∑_{k=1}^{N} sunTerm k = ∑_{k=1}^{N} red_k − Tail(N+1) − 10017/400`. -/
theorem sum_sunTerm (N : ℕ) :
    ∑ n ∈ range N, sunTerm (n + 1) = ∑ n ∈ range N, red n - tail N - 10017 / 400 := by
  induction N with
  | zero => simp [tail_zero]; norm_num
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, sunTerm_eq_red_sub]
    ring

/-- The same identity written with the summation index `k` running over `1, …, N`,
with every quantity spelled out. -/
theorem sum_sunTerm_Icc (N : ℕ) :
    ∑ k ∈ Icc 1 N, sunTerm k
      = ∑ k ∈ Icc 1 N, (1 / ((k : ℝ) * (-8) ^ k * (Nat.choose (4 * k) k : ℝ)))
            * (R1 k * ((harmonic (4 * k) : ℝ) - (harmonic (k - 1) : ℝ)) + R0 k)
        - tail N - 10017 / 400 := by
  have key := sum_sunTerm N
  have e : ∀ G : ℕ → ℝ, ∑ k ∈ Icc 1 N, G k = ∑ n ∈ range N, G (n + 1) := by
    intro G
    rw [range_eq_Ico, sum_Ico_add' G 0 N 1]
    rfl
  rw [e, e, key]
  congr 2
  apply sum_congr rfl
  intro n _
  unfold red
  rw [b_eq]
  unfold h
  simp [mul_add]

end Sun423
