module

public import Sun423.Eq423Defs
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

private noncomputable def fB (t : ℝ) : ℝ := 1 / (1 + 2 * t ^ 2)
private noncomputable def fB' (t : ℝ) : ℝ := -4 * t / (1 + 2 * t ^ 2) ^ 2

private lemma hasDeriv_fB (t : ℝ) : HasDerivAt fB (fB' t) t := by
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s ^ 2) (4 * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (2:ℝ)).const_add (1:ℝ)
    convert this using 1; ring
  have := h1.inv hD
  unfold fB fB'
  convert this using 1
  · funext s; rw [one_div]; rfl
  · ring

private lemma image_fB : fB '' Ioi 0 = Ioo 0 1 := by
  ext y
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold fB
    have hx2 : 0 < x ^ 2 := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  · rintro ⟨hy0, hy1⟩
    have hq : 0 < (1 / y - 1) / 2 := by
      have : 1 < 1 / y := by rw [lt_div_iff₀ hy0]; linarith
      linarith
    refine ⟨√((1 / y - 1) / 2), Real.sqrt_pos.2 hq, ?_⟩
    unfold fB
    rw [Real.sq_sqrt hq.le]
    field_simp
    ring

private lemma injOn_fB : InjOn fB (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) < a := ha
  have hb' : (0:ℝ) < b := hb
  unfold fB at hab
  have hA : (1 + 2 * a ^ 2) ≠ 0 := by positivity
  have hB : (1 + 2 * b ^ 2) ≠ 0 := by positivity
  field_simp at hab
  have h2 : a ^ 2 = b ^ 2 := by linarith
  exact (pow_left_inj₀ ha'.le hb'.le two_ne_zero).1 h2

private lemma cov (g G : ℝ → ℝ) (hg : IntegrableOn g (Ioo 0 1))
    (hG : ∀ t : ℝ, 0 < t → |fB' t| * g (fB t) = G t) :
    IntegrableOn G (Ioi 0) ∧ ∫ m in (0:ℝ)..1, g m = ∫ t in Ioi 0, G t := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt fB (fB' x) (Ioi 0) x :=
    fun x _ => (hasDeriv_fB x).hasDerivWithinAt
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd injOn_fB g
  have hE := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd injOn_fB g
  rw [image_fB] at hI hE
  have heq : EqOn (fun x => |fB' x| • g (fB x)) G (Ioi 0) := fun x hx => by
    simp only [smul_eq_mul]; exact hG x hx
  refine ⟨(hI.1 hg).congr_fun heq measurableSet_Ioi, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hE]
  exact setIntegral_congr_fun measurableSet_Ioi heq

private lemma mu_bounds (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1) : 0 ≤ mu m ∧ mu m ≤ 1 := by
  have hm0 := hm.1; have hm1 := hm.2
  have hm3 : m ^ 3 ≤ 1 := pow_le_one₀ hm0.le hm1.le
  unfold mu
  refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
  have : 0 ≤ m ^ 3 := by positivity
  nlinarith

private lemma int1 :
    IntegrableOn (fun m : ℝ => arctan (√(mu m / 2)) / √(mu m / 2) / (1 + m)) (Ioo 0 1) := by
  refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    unfold mu; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun m hm => ?_)
    have hm0 := hm.1
    set u := √(mu m / 2)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have ha0 : 0 ≤ arctan u := arctan_nonneg.2 hu
    have hq : arctan u / u ≤ 1 := by
      rcases hu.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [div_le_one h]; exact arctan_le_self hu
    have hq0 : 0 ≤ arctan u / u := div_nonneg ha0 hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc arctan u / u / (1 + m) ≤ arctan u / u := div_le_self hq0 (by linarith)
      _ ≤ 1 := hq

private lemma int2 :
    IntegrableOn (fun m : ℝ => log (1 + mu m / 2) / (1 + m)) (Ioo 0 1) := by
  refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    unfold mu; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun m hm => ?_)
    have hm0 := hm.1
    obtain ⟨h0, h1⟩ := mu_bounds m hm
    have hl0 : 0 ≤ log (1 + mu m / 2) := Real.log_nonneg (by linarith)
    have hl1 : log (1 + mu m / 2) ≤ 1 + mu m / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    linarith

private lemma int3 :
    IntegrableOn (fun m : ℝ => log (1 + mu m / 2) / (1 - m)) (Ioo 0 1) := by
  refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    unfold mu; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun m hm => ?_)
    have hm0 := hm.1; have hm1 := hm.2
    obtain ⟨h0, h1⟩ := mu_bounds m hm
    have hm3 : m ^ 3 ≤ 1 := pow_le_one₀ hm0.le hm1.le
    have hl0 : 0 ≤ log (1 + mu m / 2) := Real.log_nonneg (by linarith)
    have hl1 : log (1 + mu m / 2) ≤ 1 + mu m / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hmu : mu m / 2 ≤ 1 - m := by
      unfold mu; nlinarith
    have h1m : 0 < 1 - m := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl0 h1m.le), div_le_iff₀ h1m]
    linarith

private lemma int4 :
    IntegrableOn (fun m : ℝ => (24 * m - 18) / (2 + mu m)) (Ioo 0 1) := by
  refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ 9 ?_
  · apply Measurable.aestronglyMeasurable
    unfold mu; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun m hm => ?_)
    have hm0 := hm.1; have hm1 := hm.2
    obtain ⟨h0, h1⟩ := mu_bounds m hm
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 + mu m),
      div_le_iff₀ (by linarith)]
    rw [abs_le]; constructor <;> nlinarith

private lemma mu_fB (t : ℝ) : mu (fB t) / 2 = yA t ^ 2 := by
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  unfold mu fB yA; field_simp; ring

private lemma abs_fB' (t : ℝ) (ht : 0 < t) : |fB' t| = 4 * t / (1 + 2 * t ^ 2) ^ 2 := by
  unfold fB'; rw [neg_mul, neg_div, abs_neg, abs_of_pos (by positivity)]

private lemma yA_pos (t : ℝ) (ht : 0 < t) : 0 < yA t := by unfold yA; positivity

private lemma one_add_fB (t : ℝ) : 1 + fB t = 2 * (1 + t ^ 2) / (1 + 2 * t ^ 2) := by
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  unfold fB; field_simp; ring

private lemma one_sub_fB (t : ℝ) : 1 - fB t = 2 * t ^ 2 / (1 + 2 * t ^ 2) := by
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  unfold fB; field_simp; ring

private lemma pt1 (t : ℝ) (ht : 0 < t) :
    |fB' t| * (arctan (√(mu (fB t) / 2)) / √(mu (fB t) / 2) / (1 + fB t))
      = 2 * thA t * (1 + 2 * t ^ 2) / (1 + t ^ 2) := by
  rw [mu_fB, Real.sqrt_sq (yA_pos t ht).le, abs_fB' t ht, one_add_fB]
  unfold thA
  generalize arctan (yA t) = A
  unfold yA
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

private lemma pt2 (t : ℝ) (ht : 0 < t) :
    |fB' t| * (log (1 + mu (fB t) / 2) / (1 + fB t))
      = ellA t * (2 * t / ((1 + 2 * t ^ 2) * (1 + t ^ 2))) := by
  rw [mu_fB, abs_fB' t ht, one_add_fB]
  unfold ellA
  generalize log (1 + yA t ^ 2) = L
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

private lemma pt3 (t : ℝ) (ht : 0 < t) :
    |fB' t| * (log (1 + mu (fB t) / 2) / (1 - fB t))
      = ellA t * (2 / (t * (1 + 2 * t ^ 2))) := by
  rw [mu_fB, abs_fB' t ht, one_sub_fB]
  unfold ellA
  generalize log (1 + yA t ^ 2) = L
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

private lemma pt4 (t : ℝ) (ht : 0 < t) :
    |fB' t| * ((24 * fB t - 18) / (2 + mu (fB t))) = 12 * t * dthA t := by
  have hmu : mu (fB t) = 2 * yA t ^ 2 := by linarith [mu_fB t]
  rw [hmu, abs_fB' t ht, show 2 + 2 * yA t ^ 2 = 2 * (1 + yA t ^ 2) by ring]
  unfold dthA fB
  generalize yA t = y
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have hy : (1 + y ^ 2) ≠ 0 := by positivity
  field_simp
  ring

private lemma ptGA (t : ℝ) (ht : 0 < t) :
    GA t = -3 * (2 * thA t * (1 + 2 * t ^ 2) / (1 + t ^ 2))
      - 3 / 2 * (ellA t * (2 * t / ((1 + 2 * t ^ 2) * (1 + t ^ 2))))
      + 9 / 2 * (ellA t * (2 / (t * (1 + 2 * t ^ 2)))) - 12 * t * dthA t := by
  unfold GA hA
  generalize thA t = A
  generalize ellA t = L
  generalize dthA t = B
  have hD : (1 + 2 * t ^ 2) ≠ 0 := by positivity
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- Piece B. -/
theorem pieceB : IntegrableOn GA (Ioi 0) ∧
    -3 * Y1A + 3 / 2 * Lam0A - 9 / 2 * L0A - R1A = ∫ t in Ioi (0 : ℝ), GA t := by
  obtain ⟨i1, e1⟩ := cov _ _ int1 pt1
  obtain ⟨i2, e2⟩ := cov _ _ int2 pt2
  obtain ⟨i3, e3⟩ := cov _ _ int3 pt3
  obtain ⟨i4, e4⟩ := cov _ _ int4 pt4
  have j1 := i1.const_mul (-3)
  have j2 := i2.const_mul (3 / 2)
  have j3 := i3.const_mul (9 / 2)
  have hEq : EqOn (fun t => -3 * (2 * thA t * (1 + 2 * t ^ 2) / (1 + t ^ 2))
      - 3 / 2 * (ellA t * (2 * t / ((1 + 2 * t ^ 2) * (1 + t ^ 2))))
      + 9 / 2 * (ellA t * (2 / (t * (1 + 2 * t ^ 2)))) - 12 * t * dthA t) GA (Ioi 0) :=
    fun t ht => (ptGA t ht).symm
  have k12 : IntegrableOn (fun t => -3 * (2 * thA t * (1 + 2 * t ^ 2) / (1 + t ^ 2))
      - 3 / 2 * (ellA t * (2 * t / ((1 + 2 * t ^ 2) * (1 + t ^ 2))))) (Ioi 0) := j1.sub j2
  have k123 : IntegrableOn (fun t => -3 * (2 * thA t * (1 + 2 * t ^ 2) / (1 + t ^ 2))
      - 3 / 2 * (ellA t * (2 * t / ((1 + 2 * t ^ 2) * (1 + t ^ 2))))
      + 9 / 2 * (ellA t * (2 / (t * (1 + 2 * t ^ 2))))) (Ioi 0) := k12.add j3
  have hint : IntegrableOn (fun t => -3 * (2 * thA t * (1 + 2 * t ^ 2) / (1 + t ^ 2))
      - 3 / 2 * (ellA t * (2 * t / ((1 + 2 * t ^ 2) * (1 + t ^ 2))))
      + 9 / 2 * (ellA t * (2 / (t * (1 + 2 * t ^ 2)))) - 12 * t * dthA t) (Ioi 0) := k123.sub i4
  refine ⟨hint.congr_fun hEq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hEq]
  rw [integral_sub k123 i4, integral_add k12 j3,
    integral_sub j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]
  unfold Y1A Lam0A L0A R1A
  rw [e1, e2, e3, e4]
  ring

end Sun423
