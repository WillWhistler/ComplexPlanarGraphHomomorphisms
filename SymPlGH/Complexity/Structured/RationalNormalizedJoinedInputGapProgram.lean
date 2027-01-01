module

public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedSourceProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedInputGapProgram

/-!
# Input-relative gap for a physically joined normalized source

The source constructor prints the equality rows, any extra rows and
the unit-mass row as one augmented rational matrix. The gap printer
then reads that actual word, including its column marker frames.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

set_option maxRecDepth 8192

abbrev RationalNormalizedJoinedInputGapProgram.Q := ratBitEncoding
open RationalNormalizedJoinedInputGapProgram
abbrev RationalNormalizedJoinedInputGapProgram.QL := listBitEncoding Q
abbrev RationalNormalizedJoinedInputGapProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedJoinedInputGapProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedJoinedInputGapProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedJoinedInputGapProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedJoinedInputGapProgram.Input := prodBitEncoding Basic Extra

/-- Print the input-relative normalized gap from physically supplied
base rows, extra rows and variable markers. -/
noncomputable def rationalNormalizedJoinedInputGapProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) ℚ Input Q :=
  rationalNormalizedInputGapProgram.comp
    rationalNormalizedJoinedAugmentedSourceProgram

/-- The program computes the input-relative gap of the joined augmented source. -/
@[simp] theorem rationalNormalizedJoinedInputGapProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) :
    rationalNormalizedJoinedInputGapProgram.run input =
      rationalNormalizedInputGapProgram.run
        (rationalNormalizedJoinedAugmentedSourceProgram.run input) := rfl

/-- Print the half-gap tolerance from the same physical normalized
source. -/
noncomputable def rationalNormalizedJoinedHalfInputGapProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) ℚ Input Q :=
  rationalNormalizedHalfInputGapProgram.comp
    rationalNormalizedJoinedAugmentedSourceProgram

/-- The program computes half of the input-relative gap of the joined augmented source. -/
@[simp] theorem rationalNormalizedJoinedHalfInputGapProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) :
    rationalNormalizedJoinedHalfInputGapProgram.run input =
      rationalNormalizedHalfInputGapProgram.run
        (rationalNormalizedJoinedAugmentedSourceProgram.run input) := rfl

end SymPlGH.Complexity.Structured
