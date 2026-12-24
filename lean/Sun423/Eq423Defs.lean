/-
Definitions for the proof of Conjecture 4.21, eq. (4.23)  (paper `sun_harmonic.tex`, §4):

  ∑_{k≥1} [(77k²−53k+10)(H_{2k−1}−H_{k−1}) − (209k²−113k+18)/(2k)] / (k(3k−1)(3k−2)(−2)^k C(4k,k))
     = 3 log² 2.

Proof outline (four pieces):
  A. (series → m-integrals)   HasSum term423 (−3·Y1A + 3/2·Lam0A − 9/2·L0A − R1A)
  B. (m = 1/(1+2t²))          −3·Y1A + 3/2·Lam0A − 9/2·L0A − R1A = ∫_{t>0} GA t,  GA integrable on (0,∞)
  C. (complex dilogarithm)    ∫_{t>0} GA = −π² + 6 ∫_{t>0} KA
  D. (elementary integrals)   ∫_{t>0} KA = (π²/6 + 2 log² 2)/4 + π²/8,  KA integrable on (0,∞)
-/
module

public import Sun423.Conj421

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- `μ(m) = m³(1 − m)`. -/
noncomputable def mu (m : ℝ) : ℝ := m ^ 3 * (1 - m)

/-- `Y₁ = ∫₀¹ A(z(m)) dm/(1+m)` with `z = −μ/2` and `A(−y²) = arctan y / y`. -/
noncomputable def Y1A : ℝ :=
  ∫ m in (0 : ℝ)..1, arctan (√(mu m / 2)) / √(mu m / 2) / (1 + m)

/-- `Λ₀ = −∫₀¹ log(1 − z(m)) dm/(1+m)`. -/
noncomputable def Lam0A : ℝ := -∫ m in (0 : ℝ)..1, log (1 + mu m / 2) / (1 + m)

/-- `L₀ = −∫₀¹ log(1 − z(m)) dm/(1−m)`. -/
noncomputable def L0A : ℝ := -∫ m in (0 : ℝ)..1, log (1 + mu m / 2) / (1 - m)

/-- `R₁ = ∫₀¹ (24m − 18)/(2 + μ(m)) dm`. -/
noncomputable def R1A : ℝ := ∫ m in (0 : ℝ)..1, (24 * m - 18) / (2 + mu m)

/-- `y(t) = t/(1+2t²)²`. -/
noncomputable def yA (t : ℝ) : ℝ := t / (1 + 2 * t ^ 2) ^ 2

/-- `θ(t) = arctan y(t)`. -/
noncomputable def thA (t : ℝ) : ℝ := arctan (yA t)

/-- `ℓ(t) = log(1 + y(t)²)`. -/
noncomputable def ellA (t : ℝ) : ℝ := log (1 + yA t ^ 2)

/-- `h(t) = 9/t + 3t/(1+t²) − 24t/(1+2t²)`. -/
noncomputable def hA (t : ℝ) : ℝ := 9 / t + 3 * t / (1 + t ^ 2) - 24 * t / (1 + 2 * t ^ 2)

/-- `θ'(t) = y'(t)/(1 + y(t)²)`, with `y'(t) = (1 − 6t²)/(1+2t²)³`. -/
noncomputable def dthA (t : ℝ) : ℝ := (1 - 6 * t ^ 2) / (1 + 2 * t ^ 2) ^ 3 / (1 + yA t ^ 2)

/-- The integrand `GA = ℓ h − 6 θ (1+2t²)/(1+t²) − 12 t θ'` (paper eq. (A-GA)). -/
noncomputable def GA (t : ℝ) : ℝ :=
  ellA t * hA t - 6 * thA t * (1 + 2 * t ^ 2) / (1 + t ^ 2) - 12 * t * dthA t

/-- `KA = ½ log(1+t²) [3/t + t/(1+t²) − 8t/(1+2t²)] + arctan t/(1+t²)`
(the real part of `Log(1+it) U'/U`). -/
noncomputable def KA (t : ℝ) : ℝ :=
  log (1 + t ^ 2) / 2 * (3 / t + t / (1 + t ^ 2) - 8 * t / (1 + 2 * t ^ 2)) + arctan t / (1 + t ^ 2)

end Sun423
