module

public import Sun423.Eq48Defs

@[expose] public section

namespace Sun423
open MeasureTheory Set Real Finset

/-- Fuss–Catalan numbers `TT n r = r/(4n+r) * C(4n+r, n)`. -/
private noncomputable def TT : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, r => (r : ℝ) * ((4 * n + 3 + r).factorial : ℝ) /
      (((n + 1).factorial : ℝ) * ((3 * n + 3 + r).factorial : ℝ))

private lemma TT_zero (r : ℕ) : TT 0 r = 1 := rfl

private lemma TT_succ_zero (n : ℕ) : TT (n + 1) 0 = 0 := by simp [TT]

private lemma TT_nonneg (k r : ℕ) : 0 ≤ TT k r := by
  rcases k with _ | n
  · simp [TT]
  · simp only [TT]; positivity

private lemma TT_rec (k t : ℕ) : TT (k + 1) (t + 1) = TT (k + 1) t + TT k (t + 4) := by
  rcases k with _ | m
  · simp only [TT, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul]
    rw [show 3 + (t + 1) = (3 + t) + 1 by ring, Nat.factorial_succ]
    have h : ((3 + t).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · simp only [TT]
    rw [show 4 * (m + 1) + 3 + (t + 1) = (4 * m + 7 + t) + 1 by ring,
      show 3 * (m + 1) + 3 + (t + 1) = (3 * m + 6 + t) + 1 by ring,
      show 4 * (m + 1) + 3 + t = 4 * m + 7 + t by ring,
      show 3 * (m + 1) + 3 + t = 3 * m + 6 + t by ring,
      show 4 * m + 3 + (t + 4) = 4 * m + 7 + t by ring,
      show 3 * m + 3 + (t + 4) = (3 * m + 6 + t) + 1 by ring,
      Nat.factorial_succ (4 * m + 7 + t), Nat.factorial_succ (3 * m + 6 + t),
      Nat.factorial_succ (m + 1)]
    have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((3 * m + 6 + t).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Convolution identity (Rothe–Hagen type). -/
private lemma conv (F : ℕ → ℕ → ℝ) (hF0 : ∀ r, F 0 r = 1)
    (hF : ∀ k t, F (k + 1) (t + 1) = F (k + 1) t + F k (t + 4)) :
    ∀ k r s, ∑ p ∈ antidiagonal k, F p.1 r * TT p.2 s = F k (r + s) := by
  intro k
  induction k with
  | zero => intro r s; simp [TT_zero, hF0]
  | succ k ih =>
    intro r s
    induction s with
    | zero =>
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp [TT_zero, TT_succ_zero]
    | succ s ihs =>
      rw [Finset.Nat.sum_antidiagonal_succ'] at ihs ⊢
      simp only [TT_zero, TT_rec, mul_add, Finset.sum_add_distrib] at ihs ⊢
      rw [ih r (s + 4), ← add_assoc, ihs, show r + (s + 1) = (r + s) + 1 by ring, hF,
        show r + (s + 4) = r + s + 4 by ring]

private lemma prod_conv (x : ℝ) (F : ℕ → ℕ → ℝ) (hF0 : ∀ r, F 0 r = 1)
    (hF : ∀ k t, F (k + 1) (t + 1) = F (k + 1) t + F k (t + 4)) (r s n : ℕ) :
    ∑ p ∈ antidiagonal n, (F p.1 r * x ^ p.1) * (TT p.2 s * x ^ p.2) = F n (r + s) * x ^ n := by
  rw [← conv F hF0 hF n r s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

private lemma TT_rec' (k t : ℕ) : TT (k + 1) (t + 1) = TT (k + 1) t + TT k (t + 4) := TT_rec k t

private lemma B_rec (k t : ℕ) :
    ((4 * (k + 1) + (t + 1)).choose (k + 1) : ℝ) =
      ((4 * (k + 1) + t).choose (k + 1) : ℝ) + ((4 * k + (t + 4)).choose k : ℝ) := by
  rw [show 4 * (k + 1) + (t + 1) = (4 * (k + 1) + t) + 1 by ring, Nat.choose_succ_succ',
    show 4 * (k + 1) + t = 4 * k + (t + 4) by ring]
  push_cast; ring

private lemma TT_one_choose (k : ℕ) : TT k 1 * (3 * (k : ℝ) + 1) = ((4 * k).choose k : ℝ) := by
  rcases k with _ | m
  · simp [TT]
  · rw [Nat.cast_choose ℝ (show m + 1 ≤ 4 * (m + 1) by omega),
      show 4 * (m + 1) - (m + 1) = 3 * m + 3 by omega]
    simp only [TT]
    rw [show 4 * m + 3 + 1 = 4 * (m + 1) by ring, show 3 * m + 3 + 1 = (3 * m + 3) + 1 by ring,
      Nat.factorial_succ (3 * m + 3)]
    have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((3 * m + 3).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

private lemma TT_two_choose (k : ℕ) :
    TT k 2 * ((3 * (k : ℝ) + 1) * (3 * k + 2)) = 2 * (4 * k + 1) * ((4 * k).choose k : ℝ) := by
  rcases k with _ | m
  · simp [TT]
  · rw [Nat.cast_choose ℝ (show m + 1 ≤ 4 * (m + 1) by omega),
      show 4 * (m + 1) - (m + 1) = 3 * m + 3 by omega]
    simp only [TT]
    rw [show 4 * m + 3 + 2 = (4 * (m + 1)) + 1 by ring,
      show 3 * m + 3 + 2 = (3 * m + 3) + 1 + 1 by ring,
      Nat.factorial_succ (4 * (m + 1)), Nat.factorial_succ (3 * m + 3 + 1),
      Nat.factorial_succ (3 * m + 3)]
    have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((3 * m + 3).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma choose_succ_rel (k : ℕ) :
    ((4 * k + 1).choose k : ℝ) * (3 * (k : ℝ) + 1) = (4 * k + 1) * ((4 * k).choose k : ℝ) := by
  have h := Nat.choose_mul_succ_eq (4 * k) k
  rw [show 4 * k + 1 - k = 3 * k + 1 by omega] at h
  have h' : (((4 * k).choose k * (4 * k + 1) : ℕ) : ℝ) = (((4 * k + 1).choose k * (3 * k + 1) : ℕ) : ℝ) := by
    rw [h]
  push_cast at h'
  linarith

private lemma TT_one_eq (k : ℕ) :
    TT k 1 = 4 * ((4 * k).choose k : ℝ) - 3 * ((4 * k + 1).choose k : ℝ) := by
  have h1 := TT_one_choose k
  have h2 := choose_succ_rel k
  have hp : (0 : ℝ) < 3 * k + 1 := by positivity
  have : (TT k 1 - (4 * ((4 * k).choose k : ℝ) - 3 * ((4 * k + 1).choose k : ℝ))) * (3 * k + 1) = 0 := by
    linear_combination h1 + 3 * h2
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma TT_succ_one_le (k : ℕ) : TT (k + 1) 1 ≤ 10 ^ k := by
  induction k with
  | zero => simp [TT]; rw [div_self (by positivity)]
  | succ m ih =>
    have e1 : (4 * (m + 1) + 3 + 1).factorial =
        (4 * m + 8) * (4 * m + 7) * (4 * m + 6) * (4 * m + 5) * (4 * m + 3 + 1).factorial := by
      rw [show 4 * (m + 1) + 3 + 1 = (4 * m + 3 + 1) + 1 + 1 + 1 + 1 by ring]
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
    have e2 : (3 * (m + 1) + 3 + 1).factorial =
        (3 * m + 7) * (3 * m + 6) * (3 * m + 5) * (3 * m + 3 + 1).factorial := by
      rw [show 3 * (m + 1) + 3 + 1 = (3 * m + 3 + 1) + 1 + 1 + 1 by ring]
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
    have e3 : (m + 1 + 1).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
    have hr : TT (m + 2) 1 = TT (m + 1) 1 *
        (4 * (4 * (m : ℝ) + 7) * (4 * m + 6) * (4 * m + 5) / ((3 * m + 7) * (3 * m + 6) * (3 * m + 5))) := by
      simp only [TT]
      rw [e1, e2, e3]
      have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((3 * m + 3 + 1).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hq : 4 * (4 * (m : ℝ) + 7) * (4 * m + 6) * (4 * m + 5) / ((3 * m + 7) * (3 * m + 6) * (3 * m + 5))
        ≤ 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hm : (0 : ℝ) ≤ m := by positivity
      nlinarith [hm, mul_nonneg hm hm, mul_nonneg (mul_nonneg hm hm) hm]
    rw [show m + 1 + 1 = m + 2 by ring, hr, pow_succ]
    have := TT_nonneg (m + 1) 1
    calc TT (m + 1) 1 * _ ≤ TT (m + 1) 1 * 10 := mul_le_mul_of_nonneg_left hq this
      _ ≤ 10 ^ m * 10 := by gcongr

private noncomputable def BB (k r : ℕ) : ℝ := ((4 * k + r).choose k : ℝ)

private lemma BB_zero (r : ℕ) : BB 0 r = 1 := by simp [BB]

private lemma BB_rec (k t : ℕ) : BB (k + 1) (t + 1) = BB (k + 1) t + BB k (t + 4) := B_rec k t

private lemma cauchy (x : ℝ) (F : ℕ → ℕ → ℝ) (hF0 : ∀ r, F 0 r = 1)
    (hF : ∀ k t, F (k + 1) (t + 1) = F (k + 1) t + F k (t + 4)) (r s : ℕ)
    (hf : Summable fun k => ‖F k r * x ^ k‖) (hg : Summable fun k => ‖TT k s * x ^ k‖) :
    HasSum (fun n => F n (r + s) * x ^ n) ((∑' k, F k r * x ^ k) * (∑' k, TT k s * x ^ k)) := by
  have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  have h2 := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  simp only [prod_conv x F hF0 hF] at h1 h2
  rw [h1]
  exact h2.of_norm.hasSum

private lemma TT_succ_one (k : ℕ) : TT (k + 1) 1 = TT k 4 := by
  have := TT_rec k 0
  rw [TT_succ_zero, zero_add] at this
  simpa using this

section MainX
variable (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 16)
include hx0 hx
set_option linter.unusedSectionVars false

private lemma f1_le (k : ℕ) : TT k 1 * x ^ k ≤ (10 * x) ^ k := by
  rcases k with _ | m
  · simp [TT]
  · rw [mul_pow]
    have := TT_succ_one_le m
    have h10 : (10 : ℝ) ^ m ≤ 10 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
    linarith

private lemma summ1n : Summable fun k => ‖TT k 1 * x ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (r := 10 * x) (by positivity) (by linarith))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (TT_nonneg _ _) (pow_nonneg hx0 _))]
  exact f1_le x hx0 hx k

private lemma summAn : Summable fun k => ‖BB k 0 * x ^ k‖ := by
  have hr : ‖10 * x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 3).add
    (summable_geometric_of_lt_one (by positivity) (show 10 * x < 1 by linarith))
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hs
  have hB : BB k 0 = TT k 1 * (3 * (k : ℝ) + 1) := by
    rw [TT_one_choose]; simp [BB]
  have hnn : 0 ≤ BB k 0 * x ^ k := by
    rw [hB]; exact mul_nonneg (mul_nonneg (TT_nonneg _ _) (by positivity)) (pow_nonneg hx0 _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, hB]
  have := f1_le x hx0 hx k
  have hk : (0 : ℝ) ≤ 3 * k + 1 := by positivity
  calc TT k 1 * (3 * (k : ℝ) + 1) * x ^ k = (3 * k + 1) * (TT k 1 * x ^ k) := by ring
    _ ≤ (3 * k + 1) * (10 * x) ^ k := mul_le_mul_of_nonneg_left this hk
    _ = 3 * ((k : ℝ) ^ 1 * (10 * x) ^ k) + (10 * x) ^ k := by ring

private lemma G_le : ∑' k, TT k 1 * x ^ k ≤ 7 / 6 := by
  have hs := (summ1n x hx0 hx).of_norm
  rw [hs.tsum_eq_zero_add]
  have h10 : 10 * x < 1 := by linarith
  have hgeo := (hasSum_geometric_of_lt_one (show 0 ≤ 10 * x by positivity) h10).mul_left x
  have hle : ∑' k, TT (k + 1) 1 * x ^ (k + 1) ≤ x * (1 - 10 * x)⁻¹ := by
    refine hasSum_le (fun k => ?_) ((summable_nat_add_iff 1).2 hs).hasSum hgeo
    have := TT_succ_one_le k
    rw [pow_succ, mul_pow]
    have : 0 ≤ x ^ k := pow_nonneg hx0 _
    calc TT (k + 1) 1 * (x ^ k * x) = x * (TT (k + 1) 1 * x ^ k) := by ring
      _ ≤ x * (10 ^ k * x ^ k) := by gcongr
  have h3 : x * (1 - 10 * x)⁻¹ ≤ 1 / 6 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  simp only [TT_zero, pow_zero, mul_one]
  linarith

/-- The main analytic facts at a fixed `x ∈ [0, 1/16]`. -/
private lemma main_x :
    HasSum (fun k => TT k 1 * x ^ k) (∑' k, TT k 1 * x ^ k) ∧
    HasSum (fun k => TT k 2 * x ^ k) ((∑' k, TT k 1 * x ^ k) ^ 2) ∧
    (∑' k, TT k 1 * x ^ k) = 1 + x * (∑' k, TT k 1 * x ^ k) ^ 4 ∧
    (∑' k, TT k 1 * x ^ k) ≤ 7 / 6 ∧
    HasSum (fun k => BB k 0 * x ^ k)
      ((∑' k, TT k 1 * x ^ k) / (4 - 3 * (∑' k, TT k 1 * x ^ k))) := by
  set G := ∑' k, TT k 1 * x ^ k with hGdef
  have hs1 := summ1n x hx0 hx
  have hG1 : HasSum (fun k => TT k 1 * x ^ k) G := hs1.of_norm.hasSum
  have hG2 : HasSum (fun k => TT k 2 * x ^ k) (G * G) := cauchy x TT TT_zero TT_rec 1 1 hs1 hs1
  have hs2 : Summable fun k => ‖TT k 2 * x ^ k‖ := by
    refine hG2.summable.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (TT_nonneg _ _) (pow_nonneg hx0 _))]
  have hG4 : HasSum (fun k => TT k 4 * x ^ k) (G * G * (G * G)) := by
    have := cauchy x TT TT_zero TT_rec 2 2 hs2 hs2
    rwa [hG2.tsum_eq] at this
  have hle : G ≤ 7 / 6 := G_le x hx0 hx
  have hGeq : G = 1 + x * G ^ 4 := by
    have h := (hasSum_nat_add_iff' 1).2 hG1
    simp only [Finset.range_one, Finset.sum_singleton, TT_zero, pow_zero, mul_one,
      TT_succ_one] at h
    have h' : HasSum (fun k => TT k 4 * x ^ (k + 1)) (x * (G * G * (G * G))) := by
      convert hG4.mul_left x using 1
      funext k; ring
    have := h.unique h'
    have e : G ^ 4 = G * G * (G * G) := by ring
    rw [e]; linarith
  refine ⟨hG1, by rw [sq]; exact hG2, hGeq, hle, ?_⟩
  -- the series `A = ∑ C(4k,k) x^k`
  set A := ∑' k, BB k 0 * x ^ k with hAdef
  have hsA := summAn x hx0 hx
  have hA : HasSum (fun k => BB k 0 * x ^ k) A := hsA.of_norm.hasSum
  have hAG : HasSum (fun k => BB k 1 * x ^ k) (A * G) := cauchy x BB BB_zero BB_rec 0 1 hsA hs1
  have hcomb : HasSum (fun k => TT k 1 * x ^ k) (4 * A - 3 * (A * G)) := by
    convert (hA.mul_left 4).sub (hAG.mul_left 3) using 1
    funext k
    rw [TT_one_eq]; simp only [BB, add_zero]; ring
  have e := hG1.unique hcomb
  have h43 : 4 - 3 * G ≠ 0 := by linarith
  rw [show G / (4 - 3 * G) = A by rw [div_eq_iff h43]; linarith]
  exact hA

end MainX

theorem piece48A : GenFun48 := by
  intro g hg0 hg
  have hg3 : g < 3 / 10 := by nlinarith [sq_nonneg g, mul_nonneg hg0 (sq_nonneg g)]
  have hpos : (0 : ℝ) < 1 + g ^ 2 := by positivity
  set x := tauC g ^ 2 / 16 with hxdef
  have hxg : x = g ^ 2 / (1 + g ^ 2) ^ 4 := by
    rw [hxdef, tauC]; field_simp; ring
  have hx0 : 0 ≤ x := by rw [hxg]; positivity
  have htau0 : 0 ≤ tauC g := by unfold tauC; positivity
  have htau1 : tauC g ≤ 1 := by
    unfold tauC
    rw [div_le_one (by positivity)]
    have : 0 ≤ (1 - g) * (1 - g ^ 3 - g ^ 2 - 3 * g) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hx : x ≤ 1 / 16 := by
    rw [hxdef]
    have : tauC g ^ 2 ≤ 1 := by nlinarith
    linarith
  obtain ⟨hG1, hG2, hGeq, hGle, hA⟩ := main_x x hx0 hx
  set G := ∑' k, TT k 1 * x ^ k with hGdef
  -- identification of the branch: G = 1 + g^2
  have hγ : 1 + g ^ 2 = 1 + x * (1 + g ^ 2) ^ 4 := by
    rw [hxg]; field_simp
  have hG1' : 1 ≤ G := by
    have : 0 ≤ x * G ^ 4 := by positivity
    linarith
  have hγle : 1 + g ^ 2 ≤ 7 / 6 := by nlinarith
  have hGγ : G = 1 + g ^ 2 := by
    set γ := 1 + g ^ 2
    have hfac : (G - γ) * (1 - x * (G ^ 3 + G ^ 2 * γ + G * γ ^ 2 + γ ^ 3)) = 0 := by
      linear_combination hGeq - hγ
    have hγ1 : 1 ≤ γ := by simp only [γ]; nlinarith
    have hS : G ^ 3 + G ^ 2 * γ + G * γ ^ 2 + γ ^ 3 ≤ 4 * (7 / 6) ^ 3 := by
      have a1 : G ^ 2 ≤ (7 / 6) ^ 2 := by nlinarith
      have a2 : γ ^ 2 ≤ (7 / 6) ^ 2 := by nlinarith
      have a3 : G ^ 3 ≤ (7 / 6) ^ 3 := by nlinarith
      have a4 : γ ^ 3 ≤ (7 / 6) ^ 3 := by nlinarith
      nlinarith [mul_le_mul a1 hγle (by linarith) (by positivity),
        mul_le_mul hGle a2 (by positivity) (by norm_num)]
    have hS0 : 0 ≤ G ^ 3 + G ^ 2 * γ + G * γ ^ 2 + γ ^ 3 := by positivity
    have : 0 < 1 - x * (G ^ 3 + G ^ 2 * γ + G * γ ^ 2 + γ ^ 3) := by nlinarith
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · linarith
  have hk1 : ∀ k : ℕ, (Nat.choose (4 * k) k : ℝ) / (3 * (k : ℝ) + 1) = TT k 1 := by
    intro k
    rw [div_eq_iff (by positivity), TT_one_choose]
  have hk2 : ∀ k : ℕ, (Nat.choose (4 * k) k : ℝ) / (3 * (k : ℝ) + 2) =
      1 / 5 * TT k 1 + 3 / 10 * TT k 2 := by
    intro k
    have e1 : TT k 1 = (Nat.choose (4 * k) k : ℝ) / (3 * (k : ℝ) + 1) := (hk1 k).symm
    have e2 : TT k 2 = 2 * (4 * k + 1) * ((4 * k).choose k : ℝ) / ((3 * (k : ℝ) + 1) * (3 * k + 2)) := by
      rw [eq_div_iff (by positivity), TT_two_choose]
    rw [e1, e2]
    have : (0 : ℝ) < 3 * k + 1 := by positivity
    have : (0 : ℝ) < 3 * k + 2 := by positivity
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h3 : 1 - 3 * g ^ 2 ≠ 0 := by nlinarith
    convert hA using 1
    · funext k; simp [BB]
    · rw [hGγ]; congr 1; ring
  · simp_rw [hk1]; rw [← hGγ]; exact hG1
  · simp_rw [hk2]
    convert (hG1.mul_left (1 / 5)).add (hG2.mul_left (3 / 10)) using 1
    · funext k; ring
    · rw [hGγ]; ring

end Sun423
