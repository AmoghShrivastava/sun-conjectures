module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

/-!
# Six series identities conjectured by Zhi-Wei Sun

This file is the statement surface: it states six identities from

  Z.-W. Sun, *New series involving binomial coefficients (II)*, arXiv:2307.03086v10,

namely Conjecture 4.23 (eq. (4.25)), Conjecture 4.21 (eqs. (4.23), (4.24)),
Conjecture 4.19 (eqs. (4.21), (4.22)) and Conjecture 4.3(i) (eq. (4.8)).
Equation numbers are those of arXiv:2307.03086v10. (Beware: the *equation* (4.23)
belongs to Conjecture 4.21, while Conjecture 4.23 is equation (4.25).)

## Conventions

* `harmonic n : ℚ` is Mathlib's harmonic number `H_n = ∑_{j=1}^n 1/j` (cast to `ℝ`);
  `Nat.choose a b` is the binomial coefficient `C(a,b)`; `π = Real.pi`; `log = Real.log`
  (natural logarithm); `√ = Real.sqrt`.
* `HasSum f s` (Mathlib) means that the series `∑ f` converges to `s` unconditionally;
  for real series this is the same as absolute convergence with sum `s`. In particular every
  statement below asserts convergence as well as the value.
* Sun's sums over `k ≥ 1` are written over the Lean index `k : ℕ = 0, 1, 2, …`, with Sun's
  summation variable equal to `k + 1`. Accordingly Sun's `k` is written `((k : ℝ) + 1)`, and
  Sun's `H_{4k-1}`, `H_{2k-1}`, `H_{k-1}`, `C(4k,k)`, `(-8)^k`, `9^{k-1}` become
  `harmonic (4 * k + 3)`, `harmonic (2 * k + 1)`, `harmonic k`, `Nat.choose (4 * (k + 1)) (k + 1)`,
  `(-8) ^ (k + 1)`, `9 ^ k`. No natural-number subtraction occurs.
  Sun's sum (4.8) starts at `k = 0` and is indexed directly by `k`.
* The second-order harmonic number `H^{(2)}_n = ∑_{j=1}^n 1/j²` is written out as a finite sum.
-/

namespace SunConjectures

open Real

/-- The non-principal Dirichlet character modulo 3, `χ_{-3}(n) = (n/3)` (Legendre symbol):
`χ(n) = 1` if `n ≡ 1 (mod 3)`, `χ(n) = -1` if `n ≡ 2 (mod 3)`, and `χ(n) = 0` if `3 ∣ n`. -/
def chi3 (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Sun's constant `K = L(2, (·/3)) = ∑_{n ≥ 1} (n/3)/n² = 1 - 1/2² + 1/4² - 1/5² + ⋯`
(the Dirichlet L-value at 2 of the character `chi3`). The series converges absolutely, so the
Mathlib `tsum` is its ordinary sum; the `n = 0` term is `0`. -/
noncomputable def K : ℝ :=
  ∑' n : ℕ, (chi3 n : ℝ) / (n : ℝ) ^ 2

/-- **Sun's Conjecture 4.23**, arXiv:2307.03086v10, eq. (4.25):
`∑_{k≥1} [(415k² − 343k + 62)(H_{4k−1} − H_{k−1}) − (581k² − 229k − 6)/(4k)]
  / (k(3k−1)(3k−2)(−8)^k C(4k,k)) = −π²/4`. -/
theorem conjecture_4_23 :
    HasSum (fun k : ℕ =>
      ((415 * ((k : ℝ) + 1) ^ 2 - 343 * ((k : ℝ) + 1) + 62)
          * ((harmonic (4 * k + 3) : ℝ) - (harmonic k : ℝ))
        - (581 * ((k : ℝ) + 1) ^ 2 - 229 * ((k : ℝ) + 1) - 6) / (4 * ((k : ℝ) + 1)))
      / (((k : ℝ) + 1) * (3 * ((k : ℝ) + 1) - 1) * (3 * ((k : ℝ) + 1) - 2) * (-8 : ℝ) ^ (k + 1)
          * (Nat.choose (4 * (k + 1)) (k + 1) : ℝ)))
      (-(π ^ 2) / 4) := by
  sorry

/-- **Sun's Conjecture 4.21, first identity**, arXiv:2307.03086v10, eq. (4.23):
`∑_{k≥1} [(77k² − 53k + 10)(H_{2k−1} − H_{k−1}) − (209k² − 113k + 18)/(2k)]
  / (k(3k−1)(3k−2)(−2)^k C(4k,k)) = 3 log² 2`. -/
theorem conjecture_4_21_eq_4_23 :
    HasSum (fun k : ℕ =>
      ((77 * ((k : ℝ) + 1) ^ 2 - 53 * ((k : ℝ) + 1) + 10)
          * ((harmonic (2 * k + 1) : ℝ) - (harmonic k : ℝ))
        - (209 * ((k : ℝ) + 1) ^ 2 - 113 * ((k : ℝ) + 1) + 18) / (2 * ((k : ℝ) + 1)))
      / (((k : ℝ) + 1) * (3 * ((k : ℝ) + 1) - 1) * (3 * ((k : ℝ) + 1) - 2) * (-2 : ℝ) ^ (k + 1)
          * (Nat.choose (4 * (k + 1)) (k + 1) : ℝ)))
      (3 * log 2 ^ 2) := by
  sorry

/-- **Sun's Conjecture 4.21, second identity**, arXiv:2307.03086v10, eq. (4.24):
`∑_{k≥1} [(77k² − 53k + 10)(2H_{4k−1} − H_{2k−1} − H_{k−1}) + 11k − 27 + 6/k]
  / (k(3k−1)(3k−2)(−2)^k C(4k,k)) = −π²/2`. -/
theorem conjecture_4_21_eq_4_24 :
    HasSum (fun k : ℕ =>
      ((77 * ((k : ℝ) + 1) ^ 2 - 53 * ((k : ℝ) + 1) + 10)
          * (2 * (harmonic (4 * k + 3) : ℝ) - (harmonic (2 * k + 1) : ℝ) - (harmonic k : ℝ))
        + 11 * ((k : ℝ) + 1) - 27 + 6 / ((k : ℝ) + 1))
      / (((k : ℝ) + 1) * (3 * ((k : ℝ) + 1) - 1) * (3 * ((k : ℝ) + 1) - 2) * (-2 : ℝ) ^ (k + 1)
          * (Nat.choose (4 * (k + 1)) (k + 1) : ℝ)))
      (-(π ^ 2) / 2) := by
  sorry

/-- **Sun's Conjecture 4.19, first identity**, arXiv:2307.03086v10, eq. (4.21):
`∑_{k≥1} 9^{k−1} [(13k² − 15k + 2)(3H_{2k−1} − 4H_{k−1}) + 12(4k − 1)]
  / (k(3k−1)(3k−2) C(4k,k)) = 27K/4`, where `K = L(2, (·/3))` (see `K`). -/
theorem conjecture_4_19_eq_4_21 :
    HasSum (fun k : ℕ =>
      9 ^ k * ((13 * ((k : ℝ) + 1) ^ 2 - 15 * ((k : ℝ) + 1) + 2)
          * (3 * (harmonic (2 * k + 1) : ℝ) - 4 * (harmonic k : ℝ))
        + 12 * (4 * ((k : ℝ) + 1) - 1))
      / (((k : ℝ) + 1) * (3 * ((k : ℝ) + 1) - 1) * (3 * ((k : ℝ) + 1) - 2)
          * (Nat.choose (4 * (k + 1)) (k + 1) : ℝ)))
      (27 * K / 4) := by
  sorry

/-- **Sun's Conjecture 4.19, second identity**, arXiv:2307.03086v10, eq. (4.22):
`∑_{k≥1} 9^{k−1} [(13k² − 15k + 2)(8H_{4k−1} − 9H_{2k−1}) − 160k + 84]
  / (k(3k−1)(3k−2) C(4k,k)) = 4π log 3/√3 − 93K/4`, where `K = L(2, (·/3))` (see `K`). -/
theorem conjecture_4_19_eq_4_22 :
    HasSum (fun k : ℕ =>
      9 ^ k * ((13 * ((k : ℝ) + 1) ^ 2 - 15 * ((k : ℝ) + 1) + 2)
          * (8 * (harmonic (4 * k + 3) : ℝ) - 9 * (harmonic (2 * k + 1) : ℝ))
        - 160 * ((k : ℝ) + 1) + 84)
      / (((k : ℝ) + 1) * (3 * ((k : ℝ) + 1) - 1) * (3 * ((k : ℝ) + 1) - 2)
          * (Nat.choose (4 * (k + 1)) (k + 1) : ℝ)))
      (4 * π * log 3 / √3 - 93 * K / 4) := by
  sorry

/-- **Sun's Conjecture 4.3(i)**, arXiv:2307.03086v10, eq. (4.8):
`∑_{k≥0} C(4k,k)/((3k+1)(3k+2)16^k) · [(11k² + 8k + 1)(H^{(2)}_{2k} + (3/4)H^{(2)}_k)
  + (4k+1)/(2k+1)] = π²/6`, where `H^{(2)}_n = ∑_{j=1}^n 1/j²`. -/
theorem conjecture_4_3_i_eq_4_8 :
    HasSum (fun k : ℕ =>
      (Nat.choose (4 * k) k : ℝ) / ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * 16 ^ k)
        * ((11 * (k : ℝ) ^ 2 + 8 * k + 1)
            * ((∑ j ∈ Finset.Icc 1 (2 * k), 1 / (j : ℝ) ^ 2)
              + 3 / 4 * (∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 2))
          + (4 * (k : ℝ) + 1) / (2 * k + 1)))
      (π ^ 2 / 6) := by
  sorry

end SunConjectures
