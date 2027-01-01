module

public import SymPlGH.Complexity.Structured.IntegerPositiveDivisorQuotient
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Complexity.Structured.IntegerToRational
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic

/-!
# Source-paid dyadic flooring of a rational

The precision is the length of a physically framed list. The power
of two is printed from those frames; signed Euclidean division floors
the scaled numerator by the positive canonical denominator.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalDyadicFloorProgram.Q := ratBitEncoding
open RationalDyadicFloorProgram
abbrev RationalDyadicFloorProgram.N := natBitEncoding
abbrev RationalDyadicFloorProgram.NL := listBitEncoding N
abbrev RationalDyadicFloorProgram.Input := prodBitEncoding Q NL

/-- Truncate a rational downward to the dyadic grid with one binary
fractional place per physical precision frame. -/
noncomputable def rationalDyadicFloorProgram :
    Program (ℚ × List ℕ) ℚ Input Q := by
  let rational := projectFirst Q NL
  let precision := projectSecond Q NL
  let power := geometricPowerFromFramedLength.comp precision
  let parts := rationalPartsProgram.comp rational
  let numerator := (projectFirst intBitEncoding N).comp parts
  let denominator := (projectSecond intBitEncoding N).comp parts
  let scaledNumerator := integerMultiplication.comp
    (numerator.fanout (naturalToInteger.comp power))
  let quotient := integerPositiveDivisorQuotientProgram.comp
    (scaledNumerator.fanout denominator)
  let quotientRational := integerToRational.comp quotient
  let scaleRational := naturalToRational.comp power
  exact rationalDivision.comp
    (quotientRational.fanout scaleRational)

/-- The program rounds a rational down to a multiple of `2 ^ (-p)`, where `p` is the length of the
    precision list. -/
@[simp] theorem rationalDyadicFloorProgram_run
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicFloorProgram.run
        (value, precision) =
      (((value.num * (2 ^ precision.length : ℤ)) /
        (value.den : ℤ) : ℤ) : ℚ) /
        (2 ^ precision.length : ℚ) := by
  simp [rationalDyadicFloorProgram,
    integerPositiveDivisorQuotientProgram_correct
      _ _ value.den_pos]

end SymPlGH.Complexity.Structured
