module

public import Sun423.PieceA
public import Sun423.PieceB
public import Sun423.PieceC
public import Sun423.PieceD

@[expose] public section

namespace Sun423
open MeasureTheory Set Real

/-- **Conjecture 4.21, eq. (4.23).** -/
theorem eq423 : HasSum term423 (3 * log 2 ^ 2) := by
  have h := pieceA
  rw [pieceB.2, pieceC pieceB.1 pieceD.1, pieceD.2] at h
  convert h using 1
  ring

/-- **Sun's Conjecture 4.21** (both identities), unconditionally. -/
theorem sun_conjecture_4_21_full :
    HasSum term423 (3 * log 2 ^ 2) ∧ HasSum term424 (-(π ^ 2) / 2) :=
  sun_conjecture_4_21 eq423

end Sun423
