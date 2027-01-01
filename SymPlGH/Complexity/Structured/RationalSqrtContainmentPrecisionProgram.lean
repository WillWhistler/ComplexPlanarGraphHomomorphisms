module

public import SymPlGH.Complexity.Structured.RationalSqrtGuardPrecisionProgram

/-!
# Source-paid square-root containment precision

Five more frames than the minimal positive-bracket guard give
six frames beyond the canonical denominator size. The minimal guard
remains available as a regression case.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalSqrtContainmentPrecisionProgram.Q := ratBitEncoding
open RationalSqrtContainmentPrecisionProgram
abbrev RationalSqrtContainmentPrecisionProgram.N := natBitEncoding
abbrev RationalSqrtContainmentPrecisionProgram.NL := listBitEncoding N

/-- Print a dyadic square-root precision with six frames beyond the
source rational's canonical denominator bit length. -/
noncomputable def rationalSqrtContainmentPrecisionProgram :
    Program ℚ (List ℕ) Q NL :=
  (appendFramedList N).comp
    (rationalSqrtGuardPrecisionProgram.fanout
      (constant Q NL [0, 0, 0, 0, 0]))

/-- The precision list has length six more than the bit size of the denominator. -/
theorem rationalSqrtContainmentPrecisionProgram_length
    (value : ℚ) :
    (rationalSqrtContainmentPrecisionProgram.run value).length =
      Nat.size value.den + 6 := by
  simp [rationalSqrtContainmentPrecisionProgram,
    appendFramedList_run,
    rationalSqrtGuardPrecisionProgram_length]

end SymPlGH.Complexity.Structured
