module

public import Sun423
public import Mathlib.Analysis.SumOverResidueClass
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Proved solution

Restates every declaration of `Challenge.lean` (same names, same types, same definition
bodies) and proves the theorems from the proof development in `Sun423/`. Comparator checks
that each declaration agrees with its `Challenge.lean` counterpart and that the proofs use only
`propext`, `Classical.choice` and `Quot.sound`.

Bridging lemmas (namespace `SunConjectures.Bridge`):
* `K_eq_Kc`: the Challenge's `K = ∑ χ₋₃(n)/n²` equals the development's
  `Sun423.Kc = ∑_{n≥0} (1/(3n+1)² − 1/(3n+2)²)` (split ℕ into residue classes mod 3);
* `H2_eq`: the development's `Sun423.H2 n = ∑_{j<n} 1/(j+1)²` equals `∑_{j=1}^n 1/j²`.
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

namespace Bridge

theorem summable_chi3 : Summable (fun n : ℕ => (chi3 n : ℝ) / (n : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  gcongr
  unfold chi3
  split_ifs <;> simp

theorem K_eq_Kc : K = Sun423.Kc := by
  have hA : Summable (fun m : ℕ => 1 / (3 * (m : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (this.comp_injective (fun a b h => by simpa using h : Function.Injective (fun m : ℕ => 3 * m + 1)))
    simp only [Function.comp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact le_rfl
  have hB : Summable (fun m : ℕ => 1 / (3 * (m : ℝ) + 2) ^ 2) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (this.comp_injective (fun a b h => by simpa using h : Function.Injective (fun m : ℕ => 3 * m + 2)))
    simp only [Function.comp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact le_rfl
  unfold K Sun423.Kc
  rw [Nat.sumByResidueClasses summable_chi3 3, Summable.tsum_sub hA hB]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : ∀ m : ℕ, ((chi3 ((0 : ZMod 3).val + 3 * m) : ℤ) : ℝ) / (((0 : ZMod 3).val + 3 * m : ℕ) : ℝ) ^ 2 = 0 := by
    intro m; simp [chi3, ZMod.val_zero]
  have h1 : ∀ m : ℕ, ((chi3 ((1 : ZMod 3).val + 3 * m) : ℤ) : ℝ) / (((1 : ZMod 3).val + 3 * m : ℕ) : ℝ) ^ 2
      = 1 / (3 * (m : ℝ) + 1) ^ 2 := by
    intro m
    have hv : (1 : ZMod 3).val = 1 := rfl
    have hc : chi3 (1 + 3 * m) = 1 := by unfold chi3; simp [Nat.add_mul_mod_self_left]
    rw [hv, hc]; push_cast; ring_nf
  have h2 : ∀ m : ℕ, ((chi3 ((2 : ZMod 3).val + 3 * m) : ℤ) : ℝ) / (((2 : ZMod 3).val + 3 * m : ℕ) : ℝ) ^ 2
      = -(1 / (3 * (m : ℝ) + 2) ^ 2) := by
    intro m
    have hv : (2 : ZMod 3).val = 2 := rfl
    have hc : chi3 (2 + 3 * m) = -1 := by unfold chi3; simp [Nat.add_mul_mod_self_left]
    rw [hv, hc]; push_cast; ring_nf
  simp only [h0, h1, h2, tsum_zero, tsum_neg, zero_add, sub_eq_add_neg]

theorem H2_eq (n : ℕ) : Sun423.H2 n = ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ 2 := by
  induction n with
  | zero => simp [Sun423.H2]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    unfold Sun423.H2
    rw [Finset.sum_range_succ]
    push_cast; ring

end Bridge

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
  exact Sun423.sun_conjecture_4_23_explicit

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
  have h := Sun423.sun_conjecture_4_21_full.1
  unfold Sun423.term423 Sun423.PA at h
  exact h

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
  have h := Sun423.sun_conjecture_4_21_full.2
  unfold Sun423.term424 Sun423.PA at h
  exact h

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
  have h := Sun423.sun_conjecture_4_19.1
  unfold Sun423.term421 Sun423.P9 at h
  rw [Bridge.K_eq_Kc, show 27 * Sun423.Kc / 4 = 27 / 4 * Sun423.Kc by ring]
  exact h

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
  have h := Sun423.sun_conjecture_4_19.2
  unfold Sun423.term422 Sun423.P9 at h
  rw [Bridge.K_eq_Kc, show 93 * Sun423.Kc / 4 = 93 / 4 * Sun423.Kc by ring]
  exact h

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
  have h := Sun423.sun_conjecture_4_3_i
  unfold Sun423.term48 at h
  simp only [Bridge.H2_eq] at h
  exact h

end SunConjectures
