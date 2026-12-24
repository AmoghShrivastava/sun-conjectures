/-
Part (b): the algebraic certificates of the integration step (Hermite reduction),
as identities of rational functions in `t`, proved by `field_simp`/`ring`.

Notation:  `E(t) = 8 + t(1−t)³ = 8(1 − z(t))` with `z(t) = −t(1−t)³/8`
(so `E = −(t+1)(t³−4t²+7t−8)`), and `E'(t) = (1−t)²(1−4t)`.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Sun423

/-- `E(t) = 8 + t(1−t)³`. -/
noncomputable def E (t : ℝ) : ℝ := 8 + t * (1 - t) ^ 3

/-- `E'(t) = (1−t)²(1−4t)`. -/
noncomputable def E' (t : ℝ) : ℝ := (1 - t) ^ 2 * (1 - 4 * t)

theorem E_factor (t : ℝ) : E t = -(t + 1) * (t ^ 3 - 4 * t ^ 2 + 7 * t - 8) := by
  unfold E; ring

theorem E_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < E t := by
  unfold E
  have : 0 ≤ t * (1 - t) ^ 3 := mul_nonneg h0 (pow_nonneg (by linarith) 3)
  linarith

/-- Numerator polynomial `Nq`. -/
noncomputable def Nq (t : ℝ) : ℝ :=
  4055 * t ^ 7 - 26346 * t ^ 6 + 71793 * t ^ 5 - 105244 * t ^ 4 + 111225 * t ^ 3 - 133914 * t ^ 2 + 148703 * t - 89280

/-- Derivative of `Nq`. -/
noncomputable def Nq' (t : ℝ) : ℝ :=
  28385 * t ^ 6 - 158076 * t ^ 5 + 358965 * t ^ 4 - 420976 * t ^ 3 + 333675 * t ^ 2 - 267828 * t + 148703

/-- Numerator polynomial `N3`. -/
noncomputable def N3 (t : ℝ) : ℝ :=
  9852 * t ^ 7 - 54741 * t ^ 6 + 124278 * t ^ 5 - 563510 * t ^ 4 + 1462668 * t ^ 3 - 1621221 * t ^ 2 + 722810 * t + 1152760

/-- Derivative of `N3`. -/
noncomputable def N3' (t : ℝ) : ℝ :=
  68964 * t ^ 6 - 328446 * t ^ 5 + 621390 * t ^ 4 - 2254040 * t ^ 3 + 4388004 * t ^ 2 - 3242442 * t + 722810

/-- `Um(t) = −(1/t) ∑_{k≥1} R1(k) z(t)^k`, in closed form (a rational function of `t`):
`∑_k k^j z^k` is `z/(1−z)`, `z/(1−z)²`, `z(1+z)/(1−z)³` for `j = 0,1,2`. -/
noncomputable def Um (t : ℝ) : ℝ :=
  (1 - t) ^ 3 / 8 * (371 / 5 * 8 / E t - 17111 / 40 * 64 / E t ^ 2
    + 5395 / 8 * 512 * (1 - t * (1 - t) ^ 3 / 8) / E t ^ 3)

/-- `W(t) = (1/t) ∑_{k≥1} (polynomial part of R0)(k) z(t)^k`, in closed form. -/
noncomputable def W (t : ℝ) : ℝ :=
  -(1 - t) ^ 3 / 8 * (-18829 / 200 * 8 / E t + 536361 / 400 * 64 / E t ^ 2
    - 42579 / 16 * 512 * (1 - t * (1 - t) ^ 3 / 8) / E t ^ 3)

/-- Hermite reduction, logarithmic part:
`d/dt[ −t·Nq/(40E²) ] + (89/5) E'/E = Um − 3/(1+t)`. -/
theorem hermite_log (t : ℝ) (hE : E t ≠ 0) (h1 : 1 + t ≠ 0) :
    -(Nq t + t * Nq' t) / (40 * E t ^ 2) + t * Nq t * (2 * E' t) / (40 * E t ^ 3)
        + 89 / 5 * E' t / E t
      = Um t - 3 / (1 + t) := by
  unfold Um Nq Nq' E' at *
  unfold E at *
  field_simp
  ring

/-- Hermite reduction, rational part:
`−Nq/(40E²) + d/dt[ N3/(50E²) ] + (1222/25) E'/E = W`. -/
theorem hermite_rat (t : ℝ) (hE : E t ≠ 0) :
    -Nq t / (40 * E t ^ 2) + (N3' t / (50 * E t ^ 2) - N3 t * (2 * E' t) / (50 * E t ^ 3))
        + 1222 / 25 * E' t / E t
      = W t := by
  unfold W Nq N3 N3' E' at *
  unfold E at *
  field_simp
  ring

/-- Boundary values: `N3(1)/(50 E(1)²) − N3(0)/(50 E(0)²) = 10017/400`. -/
theorem boundary_value : N3 1 / (50 * E 1 ^ 2) - N3 0 / (50 * E 0 ^ 2) = 10017 / 400 := by
  unfold N3 E; norm_num

end Sun423
