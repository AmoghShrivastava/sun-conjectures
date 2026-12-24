/-
Definitions for Sun's Conjecture 4.19 (arXiv:2307.03086v10, eqs. (4.21), (4.22)):

  (4.21) ∑_{k≥1} 9^{k−1} [(13k²−15k+2)(3H_{2k−1} − 4H_{k−1}) + 12(4k−1)] / (k(3k−1)(3k−2) C(4k,k))
           = 27K/4,
  (4.22) ∑_{k≥1} 9^{k−1} [(13k²−15k+2)(8H_{4k−1} − 9H_{2k−1}) − 160k + 84] / (k(3k−1)(3k−2) C(4k,k))
           = 4π log 3/√3 − 93K/4,
  K = L(2, (·/3)) = ∑_{n≥0} (1/(3n+1)² − 1/(3n+2)²) = 1 − 1/2² + 1/4² − 1/5² + ⋯.

Proof (paper `sun_harmonic.tex`, §5) in real form: with Φ(m) = m² + pm + q (complex), the paper's
`Im ∫ f Φ'/Φ dm` equals `(√3/2) ∫ f ω dm` with the real weight ω below.
  R:  the two series equal explicit combinations of IA9, IL9, IM9, IJ9;
  E1: IL9 = 2 IM9 − 4π log 3/(3√3) + K                       (paper (B-ImLam));
  E2: IA9 = 2 IX0 − IM9 − 2π log 3/(3√3) − 5K/2 + 2 IJ9       (paper (B-ImY), (B-J));
  E3: 3 IX0 + IM9 = 8π log 3/(3√3) − 2K                       (paper Lemma B-dilog).
-/
module

public import Sun423.Eq423Defs

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- Sun's constant `K = L(2, (·/3)) = ∑_{n≥0} (1/(3n+1)² − 1/(3n+2)²)`. -/
noncomputable def Kc : ℝ := ∑' n : ℕ, (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2)

/-- `P(k) = 13k² − 15k + 2`. -/
noncomputable def P9 (k : ℝ) : ℝ := 13 * k ^ 2 - 15 * k + 2

/-- Summand of (4.21) at `k = n + 1`. -/
noncomputable def term421 (n : ℕ) : ℝ :=
  9 ^ n * (P9 ((n : ℝ) + 1) * (3 * (harmonic (2 * n + 1) : ℝ) - 4 * (harmonic n : ℝ))
      + 12 * (4 * ((n : ℝ) + 1) - 1))
    / (((n : ℝ) + 1) * (3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2)
        * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ))

/-- Summand of (4.22) at `k = n + 1`. -/
noncomputable def term422 (n : ℕ) : ℝ :=
  9 ^ n * (P9 ((n : ℝ) + 1) * (8 * (harmonic (4 * n + 3) : ℝ) - 9 * (harmonic (2 * n + 1) : ℝ))
      - 160 * ((n : ℝ) + 1) + 84)
    / (((n : ℝ) + 1) * (3 * ((n : ℝ) + 1) - 1) * (3 * ((n : ℝ) + 1) - 2)
        * (Nat.choose (4 * (n + 1)) (n + 1) : ℝ))

/-- The real weight `ω(m) = (3m² − 6m + 2)/(1 − 9μ(m))`; `Im(Φ'/Φ) = (√3/2) ω`. -/
noncomputable def om9 (m : ℝ) : ℝ := (3 * m ^ 2 - 6 * m + 2) / (1 - 9 * mu m)

/-- `∫₀¹ A(z) ω`, `z = 9μ`, `A(z) = artanh(√z)/√z = log((1+√z)/(1−√z))/(2√z)`. -/
noncomputable def IA9 : ℝ :=
  ∫ m in (0 : ℝ)..1, log ((1 + √(9 * mu m)) / (1 - √(9 * mu m))) / (2 * √(9 * mu m)) * om9 m

/-- `∫₀¹ log(1 − 9μ) ω`. -/
noncomputable def IL9 : ℝ := ∫ m in (0 : ℝ)..1, log (1 - 9 * mu m) * om9 m

/-- `∫₀¹ log(1 − m) ω`. -/
noncomputable def IM9 : ℝ := ∫ m in (0 : ℝ)..1, log (1 - m) * om9 m

/-- `∫₀¹ log m ω`. -/
noncomputable def IX0 : ℝ := ∫ m in (0 : ℝ)..1, log m * om9 m

/-- `∫₀¹ (3 − 4m)/(1 − 9μ)`. -/
noncomputable def IJ9 : ℝ := ∫ m in (0 : ℝ)..1, (3 - 4 * m) / (1 - 9 * mu m)

end Sun423
