/-
Definitions for Sun's Conjecture 4.3(i) (arXiv:2307.03086v10, eq. (4.8)):

  ∑_{k≥0} C(4k,k)/((3k+1)(3k+2)16^k) · [ (11k²+8k+1)(H^{(2)}_{2k} + (3/4) H^{(2)}_k) + (4k+1)/(2k+1) ] = π²/6,

where H^{(2)}_n = ∑_{j=1}^n 1/j².  Proof (paper `sun_harmonic.tex`, §6):
  48A: Fuss–Catalan generating functions along x = τ(g)²/16, τ(g) = 4g/(1+g²)², G = 1 + g²;
  48B: the series equals −Q, Q = 10Li₂(ν) + 14Li₂(−ν) + 6Li₂(−ν²) − 4Li₂(−ν⁴), ν³ + ν² + ν = 1;
  48C: Q = −π²/6 (Rogers' five-term relation).
-/
module

public import Sun423.Eq423Defs

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- Second-order harmonic number `H^{(2)}_n = ∑_{j=1}^n 1/j²`. -/
noncomputable def H2 (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2

/-- Summand of (4.8). -/
noncomputable def term48 (k : ℕ) : ℝ :=
  (Nat.choose (4 * k) k : ℝ) / ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * 16 ^ k)
    * ((11 * (k : ℝ) ^ 2 + 8 * k + 1) * (H2 (2 * k) + 3 / 4 * H2 k) + (4 * (k : ℝ) + 1) / (2 * k + 1))

/-- The real dilogarithm on `[-1, 1]`: `Li₂(x) = ∑_{n≥1} xⁿ/n²`. -/
noncomputable def Li2R (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2

/-- `τ(g) = 4g/(1+g²)²`. -/
noncomputable def tauC (g : ℝ) : ℝ := 4 * g / (1 + g ^ 2) ^ 2

/-- Generating-function values (paper eq. (C-F), Lemma C-branch), for `0 ≤ g ≤ g₀`
(`g₀` the root of `g³ + g² + 3g = 1`), at `x = τ(g)²/16`, `G = 1 + g²`. -/
def GenFun48 : Prop :=
  ∀ g : ℝ, 0 ≤ g → g ^ 3 + g ^ 2 + 3 * g ≤ 1 →
    HasSum (fun k : ℕ => (Nat.choose (4 * k) k : ℝ) * (tauC g ^ 2 / 16) ^ k) ((1 + g ^ 2) / (1 - 3 * g ^ 2)) ∧
    HasSum (fun k : ℕ => (Nat.choose (4 * k) k : ℝ) / (3 * (k : ℝ) + 1) * (tauC g ^ 2 / 16) ^ k) (1 + g ^ 2) ∧
    HasSum (fun k : ℕ => (Nat.choose (4 * k) k : ℝ) / (3 * (k : ℝ) + 2) * (tauC g ^ 2 / 16) ^ k)
      ((3 * (1 + g ^ 2) ^ 2 + 2 * (1 + g ^ 2)) / 10)

/-- `Q(ν) = 10Li₂(ν) + 14Li₂(−ν) + 6Li₂(−ν²) − 4Li₂(−ν⁴)`. -/
noncomputable def Q48 (ν : ℝ) : ℝ :=
  10 * Li2R ν + 14 * Li2R (-ν) + 6 * Li2R (-ν ^ 2) - 4 * Li2R (-ν ^ 4)

end Sun423
