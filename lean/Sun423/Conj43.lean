/-
Sun's Conjecture 4.3(i), eq. (4.8), assembled from the pieces.
-/
import Sun423.Piece48A
import Sun423.Piece48C

namespace Sun423
open Real

/-- Open hypothesis 48B (paper §6.1–6.3): the series equals `−Q(ν)`. -/
def Hyp48B : Prop := ∀ ν : ℝ, 0 < ν → ν < 1 → ν ^ 3 + ν ^ 2 + ν = 1 → HasSum term48 (-Q48 ν)

/-- **Sun's Conjecture 4.3(i)**, conditional on `Hyp48B`:
`∑_{k≥0} C(4k,k)/((3k+1)(3k+2)16^k)·[(11k²+8k+1)(H^{(2)}_{2k} + ¾H^{(2)}_k) + (4k+1)/(2k+1)] = π²/6`. -/
theorem sun_conjecture_4_3_i_of (hB : Hyp48B) : HasSum term48 (π ^ 2 / 6) := by
  obtain ⟨ν, ⟨h0, h1⟩, hν⟩ : ∃ ν ∈ Set.Ioo (0 : ℝ) 1, ν ^ 3 + ν ^ 2 + ν = 1 := by
    have hc : ContinuousOn (fun x : ℝ => x ^ 3 + x ^ 2 + x) (Set.Icc 0 1) := by fun_prop
    have := intermediate_value_Ioo (zero_le_one) hc
    exact this ⟨by norm_num, by norm_num⟩
  have h := hB ν h0 h1 hν
  rwa [piece48C ν h0 h1 hν, neg_neg] at h

end Sun423
