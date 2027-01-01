module

public import SymPlGH.Complexity.Structured.RationalSourceGapProgram
public import SymPlGH.Complexity.Structured.UnaryFixedPowerOfTwo

/-!
# Physical input-relative normalized LP gap

The complete unit-augmented rational matrix word pays for the
polynomial unary exponent. A framed doubling fold then prints its
power-of-two denominator, and exact rational division prints the
half-gap used by the real inequality system.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedInputGapProgram.Q := ratBitEncoding
open RationalNormalizedInputGapProgram
abbrev RationalNormalizedInputGapProgram.QLL := listBitEncoding (listBitEncoding Q)
abbrev RationalNormalizedInputGapProgram.U := unaryNatBitEncoding

/-- The complete source word length plus one, in unary. -/
noncomputable def normalizedSourceSizePlusOneProgram :
    Program (List (List ℚ)) ℕ QLL U := by
  let size := physicalEncodingSizeUnary QLL
  let one := constant QLL U 1
  exact addUnary.comp (size.fanout one)

/-- The program computes `S + 1` in unary, where `S` is the size of the matrix word. -/
@[simp] theorem normalizedSourceSizePlusOneProgram_run
    (word : List (List ℚ)) :
    normalizedSourceSizePlusOneProgram.run word =
      QLL.size word + 1 := by
  simp [normalizedSourceSizePlusOneProgram]

/-- The fifth power of the source length plus one, in unary. -/
noncomputable def normalizedSourcePowerFiveUnaryProgram :
    Program (List (List ℚ)) ℕ QLL U := by
  let t := normalizedSourceSizePlusOneProgram
  let t2 := mulUnary.comp (t.fanout t)
  let t4 := mulUnary.comp (t2.fanout t2)
  exact mulUnary.comp (t4.fanout t)

/-- The program computes `(S + 1) ^ 5` in unary. -/
@[simp] theorem normalizedSourcePowerFiveUnaryProgram_run
    (word : List (List ℚ)) :
    normalizedSourcePowerFiveUnaryProgram.run word =
      (QLL.size word + 1) ^ 5 := by
  simp only [normalizedSourcePowerFiveUnaryProgram,
    Program.comp_run, Program.fanout_run, mulUnary_run,
    normalizedSourceSizePlusOneProgram_run]
  ring

/-- The polynomial input-relative phase-I exponent, in unary. -/
noncomputable def normalizedSourceGapExponentUnaryProgram :
    Program (List (List ℚ)) ℕ QLL U := by
  let t5 := normalizedSourcePowerFiveUnaryProgram
  let scaled := (fixedPowerOfTwoUnary 24).comp t5
  let one := constant QLL U 1
  let p := addUnary.comp (scaled.fanout one)
  let square := mulUnary.comp (p.fanout p)
  exact (fixedPowerOfTwoUnary 3).comp square

/-- The program computes the gap exponent `8 (2 ^ 24 (S + 1) ^ 5 + 1) ^ 2` in unary. -/
@[simp] theorem normalizedSourceGapExponentUnaryProgram_run
    (word : List (List ℚ)) :
    normalizedSourceGapExponentUnaryProgram.run word =
      8 * (16777216 * (QLL.size word + 1) ^ 5 + 1) ^ 2 := by
  simp only [normalizedSourceGapExponentUnaryProgram,
    Program.comp_run, Program.fanout_run,
    fixedPowerOfTwoUnary_run, mulUnary_run,
    addUnary_run, normalizedSourcePowerFiveUnaryProgram_run,
    constant_run]
  norm_num
  ring

/-- Print the input-relative phase-I gap from the actual framed
unit-augmented rational source word. -/
noncomputable def rationalNormalizedInputGapProgram :
    Program (List (List ℚ)) ℚ QLL Q := by
  let denominator := geometricPowerFromFramedLength.comp
    (unaryRange.comp normalizedSourceGapExponentUnaryProgram)
  exact rationalInverse.comp
    (naturalToRational.comp denominator)

/-- The program computes the input-relative gap `2 ^ (-8 (2 ^ 24 (S + 1) ^ 5 + 1) ^ 2)`, where `S`
    is the size of the matrix word. -/
@[simp] theorem rationalNormalizedInputGapProgram_run
    (word : List (List ℚ)) :
    rationalNormalizedInputGapProgram.run word =
      (1 : ℚ) /
        (2 ^ (8 *
          (16777216 * (QLL.size word + 1) ^ 5 + 1) ^ 2) : ℕ) := by
  simp only [rationalNormalizedInputGapProgram,
    Program.comp_run,
    geometricPowerFromFramedLength_run,
    unaryRange_run, rationalInverse_run,
    naturalToRational_run,
    normalizedSourceGapExponentUnaryProgram_run,
    List.length_range]
  rw [one_div]

/-- Print the half-gap tolerance used by the real inequality rows. -/
noncomputable def rationalNormalizedHalfInputGapProgram :
    Program (List (List ℚ)) ℚ QLL Q := by
  let two := constant QLL Q 2
  exact rationalDivision.comp
    (rationalNormalizedInputGapProgram.fanout two)

/-- The program computes half of the input-relative gap. -/
@[simp] theorem rationalNormalizedHalfInputGapProgram_run
    (word : List (List ℚ)) :
    rationalNormalizedHalfInputGapProgram.run word =
      ((1 : ℚ) /
        (2 ^ (8 *
          (16777216 * (QLL.size word + 1) ^ 5 + 1) ^ 2) : ℕ)) / 2 := by
  simp only [rationalNormalizedHalfInputGapProgram,
    Program.comp_run, Program.fanout_run,
    rationalDivision_run, constant_run,
    rationalNormalizedInputGapProgram_run]

end SymPlGH.Complexity.Structured
