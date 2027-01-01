module

public import SymPlGH.Complexity.Structured.IntegerAbsoluteRationalProgram
public import SymPlGH.Complexity.Structured.IntegerToRational
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid normalization of a printed LP cut

The positive rational scale is one plus the sum of absolute integer
coefficients. Dividing every coefficient and the bound by this scale
preserves the inequality, including the zero-row case.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalPrintedInequalityNormalizeProgram.I := intBitEncoding
open RationalPrintedInequalityNormalizeProgram
abbrev RationalPrintedInequalityNormalizeProgram.IL := listBitEncoding I
abbrev RationalPrintedInequalityNormalizeProgram.Q := ratBitEncoding
abbrev RationalPrintedInequalityNormalizeProgram.QL := listBitEncoding Q
abbrev RationalPrintedInequalityNormalizeProgram.Input := prodBitEncoding IL Q
abbrev RationalPrintedInequalityNormalizeProgram.Output := prodBitEncoding QL Q

/-- The exact positive scale used for a printed integer row. -/
noncomputable def rationalPrintedInequalityScaleProgram :
    Program (List ℤ) ℚ IL Q := by
  let absolute := mapFramedList integerAbsoluteRationalProgram
  let sum := rationalListSum.comp absolute
  let one := constant IL Q (1 : ℚ)
  exact rationalAddition.comp (one.fanout sum)

/-- The scale is one plus the sum of the absolute coefficients. -/
@[simp] theorem rationalPrintedInequalityScaleProgram_run
    (coefficients : List ℤ) :
    rationalPrintedInequalityScaleProgram.run coefficients =
      1 + (coefficients.map
        fun value : ℤ => |(value : ℚ)|).sum := by
  have habsolute :
      coefficients.map integerAbsoluteRationalProgram.run =
        coefficients.map
          (fun value : ℤ => |(value : ℚ)|) := by
    apply List.map_congr_left
    intro value _
    exact integerAbsoluteRationalProgram_run value
  simp [rationalPrintedInequalityScaleProgram, habsolute]

/-- Divide the integer coefficient list and rational bound by the
same positive source-computed rational scale. -/
noncomputable def rationalPrintedInequalityNormalizeProgram :
    Program (List ℤ × ℚ) (List ℚ × ℚ)
      Input Output := by
  let coefficients := projectFirst IL Q
  let rhs := projectSecond IL Q
  let scale := rationalPrintedInequalityScaleProgram.comp
    coefficients
  let rationalCoefficients :=
    (mapFramedList integerToRational).comp coefficients
  let normalizedCoefficients :=
    (retainedWordRow
      (rationalDivision.comp (swapProduct Q Q))).comp
        (scale.fanout rationalCoefficients)
  let normalizedRHS := rationalDivision.comp
    (rhs.fanout scale)
  exact normalizedCoefficients.fanout normalizedRHS

/-- The program divides every coefficient and the bound by the scale. -/
@[simp] theorem rationalPrintedInequalityNormalizeProgram_run
    (coefficients : List ℤ) (rhs : ℚ) :
    rationalPrintedInequalityNormalizeProgram.run
        (coefficients, rhs) =
      let scale := 1 +
        (coefficients.map
          fun value : ℤ => |(value : ℚ)|).sum
      (coefficients.map
          (fun value : ℤ => (value : ℚ) / scale),
        rhs / scale) := by
  have hcast :
      coefficients.map integerToRational.run =
        coefficients.map (fun value : ℤ => (value : ℚ)) := by
    apply List.map_congr_left
    intro value _
    exact integerToRational_run value
  simp [rationalPrintedInequalityNormalizeProgram,
    hcast, Function.comp_def]

end SymPlGH.Complexity.Structured
