module

public import SymPlGH.Complexity.Structured.NaturalSqrt
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtArgumentProgram

/-!
# Source-paid rational square-root bracket

The precision is the number of physical frames in the input list. The
program prints the scaled rational floor, takes its exact integer square
root, and divides by the matching power of two.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalDyadicSqrtProgram.Q := ratBitEncoding
open RationalDyadicSqrtProgram
abbrev RationalDyadicSqrtProgram.N := natBitEncoding
abbrev RationalDyadicSqrtProgram.NL := listBitEncoding N
abbrev RationalDyadicSqrtProgram.Input := prodBitEncoding Q NL

/-- Print a rational lower dyadic bracket for the real square root of a
nonnegative rational, using a standard-TM2 polynomial-time program. The
operation is total for every rational input. -/
noncomputable def rationalDyadicSqrtProgram :
    Program (ℚ × List ℕ) ℚ Input Q := by
  let argument := rationalDyadicSqrtArgumentProgram
  let numerator := naturalSqrt.comp argument
  let precision := projectSecond Q NL
  let power := geometricPowerFromFramedLength.comp precision
  exact rationalDivision.comp
    ((naturalToRational.comp numerator).fanout
      (naturalToRational.comp power))

/-- The program computes the integer square root of the scaled argument divided by `2 ^ p`, a
    dyadic lower approximation of the square root. -/
@[simp] theorem rationalDyadicSqrtProgram_run
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicSqrtProgram.run
        (value, precision) =
      (Nat.sqrt
        (rationalDyadicSqrtArgumentProgram.run
          (value, precision)) : ℚ) /
        (2 : ℚ) ^ precision.length := by
  simp [rationalDyadicSqrtProgram]

/-- The rational reciprocal of the printed lower bracket. It is total
for all inputs; the bridge proves its accuracy under explicit
positivity and precision hypotheses. -/
noncomputable def rationalDyadicSqrtReciprocalProgram :
    Program (ℚ × List ℕ) ℚ Input Q :=
  rationalDivision.comp
    ((constant Input Q 1).fanout
      rationalDyadicSqrtProgram)

/-- The program returns the reciprocal of the dyadic square-root approximation. -/
@[simp] theorem rationalDyadicSqrtReciprocalProgram_run
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicSqrtReciprocalProgram.run
        (value, precision) =
      1 / rationalDyadicSqrtProgram.run
        (value, precision) := rfl

end SymPlGH.Complexity.Structured
