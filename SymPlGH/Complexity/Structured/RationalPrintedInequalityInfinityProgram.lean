module

public import SymPlGH.Complexity.Structured.RationalListMaximum
public import SymPlGH.Complexity.Structured.IntegerAbsoluteRationalProgram
public import SymPlGH.Complexity.Structured.IntegerToRational
public import SymPlGH.Complexity.Structured.RationalFirstNonzeroProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid unit-infinity normalization of integer cuts

The scale is the maximum absolute integer coefficient. A zero
coefficient row produces `none`; a nonzero row is divided by its
positive maximum and produces a unit-infinity rational normal.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalPrintedInequalityInfinityProgram.I := intBitEncoding
open RationalPrintedInequalityInfinityProgram
abbrev RationalPrintedInequalityInfinityProgram.IL := listBitEncoding I
abbrev RationalPrintedInequalityInfinityProgram.Q := ratBitEncoding
abbrev RationalPrintedInequalityInfinityProgram.QL := listBitEncoding Q
abbrev RationalPrintedInequalityInfinityProgram.Input := prodBitEncoding IL Q
abbrev RationalPrintedInequalityInfinityProgram.Output := prodBitEncoding QL Q
abbrev OptionalOutput := optionBitEncoding Output

/-- Maximum absolute coefficient of a physically framed integer row. -/
noncomputable def rationalPrintedInequalityInfinityScaleProgram :
    Program (List ℤ) ℚ IL Q :=
  rationalListMaximumProgram.comp
    (mapFramedList integerAbsoluteRationalProgram)

/-- The program computes the maximum absolute value of the integer coefficients. -/
@[simp] theorem rationalPrintedInequalityInfinityScaleProgram_run
    (coefficients : List ℤ) :
    rationalPrintedInequalityInfinityScaleProgram.run
        coefficients =
      (coefficients.map
        fun coefficient : ℤ => |(coefficient : ℚ)|).foldl max 0 := by
  have habsolute :
      coefficients.map integerAbsoluteRationalProgram.run =
        coefficients.map
          (fun coefficient : ℤ => |(coefficient : ℚ)|) := by
    apply List.map_congr_left
    intro coefficient _
    exact integerAbsoluteRationalProgram_run coefficient
  simp [rationalPrintedInequalityInfinityScaleProgram,
    habsolute]

/-- Normalize a nonzero integer row by its maximum absolute
coefficient. An all-zero coefficient row is reported separately. -/
noncomputable def rationalPrintedInequalityInfinityProgram :
    Program (List ℤ × ℚ) (Option (List ℚ × ℚ))
      Input OptionalOutput := by
  let coefficients := projectFirst IL Q
  let rhs := projectSecond IL Q
  let scale :=
    rationalPrintedInequalityInfinityScaleProgram.comp
      coefficients
  let rationalCoefficients :=
    (mapFramedList integerToRational).comp coefficients
  let normalizedCoefficients :=
    (retainedWordRow
      (rationalDivision.comp (swapProduct Q Q))).comp
        (scale.fanout rationalCoefficients)
  let normalizedRHS :=
    rationalDivision.comp (rhs.fanout scale)
  let normalizedRow :=
    normalizedCoefficients.fanout normalizedRHS
  let present := (optionSome Output).comp normalizedRow
  let absent := constant Input OptionalOutput none
  let nonzero := rationalNonzeroProgram.comp scale
  exact (selectByBool OptionalOutput).comp
    (nonzero.fanout (present.fanout absent))

/-- The program divides a nonzero inequality by its maximum absolute coefficient, and returns
    `none` for a zero row. -/
@[simp] theorem rationalPrintedInequalityInfinityProgram_run
    (coefficients : List ℤ) (rhs : ℚ) :
    rationalPrintedInequalityInfinityProgram.run
        (coefficients, rhs) =
      let scale :=
        (coefficients.map
          fun coefficient : ℤ => |(coefficient : ℚ)|).foldl max 0
      if scale = 0 then none
      else some
        (coefficients.map
          (fun coefficient : ℤ => (coefficient : ℚ) / scale),
          rhs / scale) := by
  have hcast :
      coefficients.map integerToRational.run =
        coefficients.map (fun value : ℤ => (value : ℚ)) := by
    apply List.map_congr_left
    intro value _
    exact integerToRational_run value
  simp [rationalPrintedInequalityInfinityProgram,
    rationalPrintedInequalityInfinityScaleProgram_run,
    hcast, Function.comp_def]

end SymPlGH.Complexity.Structured
