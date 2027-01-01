module

public import SymPlGH.Complexity.Structured.IntegerAbsoluteRationalProgram
public import SymPlGH.Complexity.Structured.IntegerToRational
public import SymPlGH.Complexity.Structured.IntegerAddition
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Two relaxed inequalities from one cleared rational equality row

The rowwise clearing machine supplies an integer coefficient list and
integer right-hand side. This standard-TM2 program prints the upper
and lower inequalities with a shared absolute-coefficient scale and a
supplied rational tolerance.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedClearedRowInequalitiesProgram.I := intBitEncoding
open RationalNormalizedClearedRowInequalitiesProgram
abbrev RationalNormalizedClearedRowInequalitiesProgram.IL := listBitEncoding I
abbrev RationalNormalizedClearedRowInequalitiesProgram.Q := ratBitEncoding
abbrev RationalNormalizedClearedRowInequalitiesProgram.Cleared := prodBitEncoding IL I
abbrev RationalNormalizedClearedRowInequalitiesProgram.Input := prodBitEncoding Cleared Q
abbrev RationalNormalizedClearedRowInequalitiesProgram.Row := prodBitEncoding IL Q
abbrev RationalNormalizedClearedRowInequalitiesProgram.Output := prodBitEncoding Row Row

/-- Print both row orientations and their relaxed rational bounds. -/
noncomputable def rationalNormalizedClearedRowInequalitiesProgram :
    Program ((List ℤ × ℤ) × ℚ)
      ((List ℤ × ℚ) × (List ℤ × ℚ)) Input Output := by
  let cleared := projectFirst Cleared Q
  let epsilon := projectSecond Cleared Q
  let coefficients := (projectFirst IL I).comp cleared
  let rhs := (projectSecond IL I).comp cleared
  let absoluteCoefficients :=
    (mapFramedList integerAbsoluteRationalProgram).comp coefficients
  let scale := rationalListSum.comp absoluteCoefficients
  let slack := rationalMultiplication.comp
    (epsilon.fanout scale)
  let upperRHS := rationalAddition.comp
    ((integerToRational.comp rhs).fanout slack)
  let lowerRHS := rationalAddition.comp
    ((integerToRational.comp
      (integerNegation.comp rhs)).fanout slack)
  let lowerCoefficients :=
    (mapFramedList integerNegation).comp coefficients
  exact (coefficients.fanout upperRHS).fanout
    (lowerCoefficients.fanout lowerRHS)

/-- The program prints the two inequalities `a · x ≤ b + ε ‖a‖₁` and `-a · x ≤ -b + ε ‖a‖₁`
    relaxing the equality `a · x = b`. -/
@[simp] theorem rationalNormalizedClearedRowInequalitiesProgram_run
    (coefficients : List ℤ) (rhs : ℤ) (epsilon : ℚ) :
    rationalNormalizedClearedRowInequalitiesProgram.run
        ((coefficients, rhs), epsilon) =
      ((coefficients,
          (rhs : ℚ) + epsilon *
            (coefficients.map fun value : ℤ => |(value : ℚ)|).sum),
        (coefficients.map Neg.neg,
          (-rhs : ℚ) + epsilon *
            (coefficients.map fun value : ℤ => |(value : ℚ)|).sum)) := by
  simp [rationalNormalizedClearedRowInequalitiesProgram]
  left
  induction coefficients with
  | nil => simp
  | cons head tail ih =>
      simp [integerAbsoluteRationalProgram_run, ih]

end SymPlGH.Complexity.Structured
