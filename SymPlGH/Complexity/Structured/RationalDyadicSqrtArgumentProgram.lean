module

public import SymPlGH.Complexity.Structured.RationalDyadicFloorProgram
public import SymPlGH.Complexity.Structured.RationalNaturalCast

/-!
# Source-paid integer argument for a dyadic square root

The physical precision frames print `2^p`. Squaring that power and
scaling the canonical numerator gives the nonnegative integer
`⌊q·2^(2p)⌋₊` after signed Euclidean division and truncation to a
natural number. The integer square root of this output is a separate
machine construction.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalDyadicSqrtArgumentProgram.Q := ratBitEncoding
open RationalDyadicSqrtArgumentProgram
abbrev RationalDyadicSqrtArgumentProgram.N := natBitEncoding
abbrev RationalDyadicSqrtArgumentProgram.NL := listBitEncoding N
abbrev RationalDyadicSqrtArgumentProgram.Input := prodBitEncoding Q NL

/-- Print the nonnegative integer to be square-rooted at a precision
paid by a physically framed list. -/
noncomputable def rationalDyadicSqrtArgumentProgram :
    Program (ℚ × List ℕ) ℕ Input N := by
  let rational := projectFirst Q NL
  let precision := projectSecond Q NL
  let power := geometricPowerFromFramedLength.comp precision
  let powerSquare := multiplication.comp
    (power.fanout power)
  let parts := rationalPartsProgram.comp rational
  let numerator := (projectFirst intBitEncoding N).comp parts
  let denominator := (projectSecond intBitEncoding N).comp parts
  let scaledNumerator := integerMultiplication.comp
    (numerator.fanout (naturalToInteger.comp powerSquare))
  let quotient := integerPositiveDivisorQuotientProgram.comp
    (scaledNumerator.fanout denominator)
  exact integerToNatural.comp quotient

/-- The program computes the natural number `⌊q · 2 ^ (2p)⌋₊`, where `p` is the length of the
    precision list. -/
@[simp] theorem rationalDyadicSqrtArgumentProgram_run
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicSqrtArgumentProgram.run
        (value, precision) =
      ((value.num *
          (((2 ^ precision.length : ℕ) ^ 2 : ℕ) : ℤ)) /
        (value.den : ℤ)).toNat := by
  simp [rationalDyadicSqrtArgumentProgram,
    integerPositiveDivisorQuotientProgram_correct
      _ _ value.den_pos, pow_two]

end SymPlGH.Complexity.Structured
