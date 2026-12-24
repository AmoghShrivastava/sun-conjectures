/-
Sun's Conjecture 4.23 (Z.-W. Sun, arXiv:2307.03086, eq. (4.25)):

  ∑_{k ≥ 1} [ (415k² − 343k + 62)(H_{4k−1} − H_{k−1}) − (581k² − 229k − 6)/(4k) ]
              / ( k(3k−1)(3k−2)(−8)^k C(4k,k) )  =  −π²/4.

This file contains only the definitions needed to state the result.
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Sun423

/-- The `k`-th summand of Sun's series (meaningful for `k ≥ 1`):
`[(415k²−343k+62)(H_{4k−1} − H_{k−1}) − (581k²−229k−6)/(4k)] / (k(3k−1)(3k−2)(−8)^k C(4k,k))`.
Here `harmonic n = H_n = ∑_{i=1}^n 1/i` (Mathlib), and `4*k-1`, `k-1` are natural-number
subtractions, which are the true values for `k ≥ 1`. -/
noncomputable def sunTerm (k : ℕ) : ℝ :=
  ((415 * (k : ℝ) ^ 2 - 343 * k + 62) * ((harmonic (4 * k - 1) : ℝ) - (harmonic (k - 1) : ℝ))
      - (581 * (k : ℝ) ^ 2 - 229 * k - 6) / (4 * k))
    / (k * (3 * k - 1) * (3 * k - 2) * (-8) ^ k * (Nat.choose (4 * k) k : ℝ))

/-- `b n = (−1/8)^k (k−1)! (3k)! / (4k)!` with `k = n + 1`;  equals `1 / (k (−8)^k C(4k,k))`. -/
noncomputable def b (n : ℕ) : ℝ :=
  (-1 / 8) ^ (n + 1) * (n.factorial : ℝ) * ((3 * n + 3).factorial : ℝ) / ((4 * n + 4).factorial : ℝ)

/-- `h n = H_{4k} − H_{k−1}` with `k = n + 1`. -/
noncomputable def h (n : ℕ) : ℝ := (harmonic (4 * n + 4) : ℝ) - (harmonic n : ℝ)

/-- Coefficient of `h` in the reduced summand (a polynomial in `k`). -/
noncomputable def R1 (k : ℝ) : ℝ := 5395 * k ^ 2 / 8 - 17111 * k / 40 + 371 / 5

/-- Constant part of the reduced summand (polynomial part plus `-(89/5)/k`). -/
noncomputable def R0 (k : ℝ) : ℝ := -42579 * k ^ 2 / 16 + 536361 * k / 400 - 18829 / 200 - 89 / (5 * k)

/-- Gosper/telescoping certificate, part without harmonic numbers. -/
noncomputable def alpha (k : ℝ) : ℝ :=
  18 * (32832 * k ^ 5 - 50016 * k ^ 4 + 25564 * k ^ 3 - 5026 * k ^ 2 + 217 * k + 30)
    / (25 * k * (3 * k - 2) * (3 * k - 1))

/-- Gosper/telescoping certificate, coefficient of the harmonic part. -/
noncomputable def beta (k : ℝ) : ℝ :=
  -72 * (2 * k - 1) * (4 * k - 3) * (4 * k - 1) * (13 * k - 2) / (5 * (3 * k - 2) * (3 * k - 1))

/-- The telescoping "tail" `Tail(k) = b_k (α(k) + β(k) h_k)`, `k = n + 1`. -/
noncomputable def tail (n : ℕ) : ℝ := b n * (alpha (n + 1) + beta (n + 1) * h n)

/-- The reduced summand `b_k (R1(k) h_k + R0(k))`, `k = n + 1`. -/
noncomputable def red (n : ℕ) : ℝ := b n * (R1 (n + 1) * h n + R0 (n + 1))

end Sun423
