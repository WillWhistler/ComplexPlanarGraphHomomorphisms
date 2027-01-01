module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.IntegerToRational
public import SymPlGH.Complexity.Structured.RationalNonnegativeProgram
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Exact candidate test for printed rational inequalities

Each integer coefficient is cast to a rational, multiplied by the
corresponding candidate coordinate, and compared with the rational
bound. The row scanner returns the first violated physical row.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalPrintedInequalityOracleProgram.I := intBitEncoding
open RationalPrintedInequalityOracleProgram
abbrev RationalPrintedInequalityOracleProgram.IL := listBitEncoding I
abbrev RationalPrintedInequalityOracleProgram.Q := ratBitEncoding
abbrev RationalPrintedInequalityOracleProgram.QL := listBitEncoding Q
abbrev RationalPrintedInequalityOracleProgram.Row := prodBitEncoding IL Q
abbrev RationalPrintedInequalityOracleProgram.Rows := listBitEncoding Row
abbrev RationalPrintedInequalityOracleProgram.RowInput := prodBitEncoding Row QL
abbrev RationalPrintedInequalityOracleProgram.Input := prodBitEncoding Rows QL

/-- Test a printed inequality against a physically framed rational
candidate vector. Missing candidate coordinates are zero. -/
noncomputable def rationalPrintedInequalityCheckProgram :
    Program ((List ℤ × ℚ) × List ℚ) Bool
      RowInput boolBitEncoding := by
  let row := projectFirst Row QL
  let vector := projectSecond Row QL
  let coefficients := (projectFirst IL Q).comp row
  let rhs := (projectSecond IL Q).comp row
  let rationalCoefficients :=
    (mapFramedList integerToRational).comp coefficients
  let dot := rationalDotProductProgram.comp
    (rationalCoefficients.fanout vector)
  let residual := rationalSubtraction.comp (rhs.fanout dot)
  exact rationalNonnegativeProgram.comp residual

/-- The program decides whether the candidate satisfies the inequality `a · x ≤ b`. -/
@[simp] theorem rationalPrintedInequalityCheckProgram_run
    (coefficients : List ℤ) (rhs : ℚ)
    (vector : List ℚ) :
    rationalPrintedInequalityCheckProgram.run
        ((coefficients, rhs), vector) =
      decide (rationalDotProductProgram.run
        (coefficients.map fun value : ℤ => (value : ℚ), vector) ≤
          rhs) := by
  have hcast :
      coefficients.map integerToRational.run =
        coefficients.map (fun value : ℤ => (value : ℚ)) := by
    apply List.map_congr_left
    intro value _
    exact integerToRational_run value
  simp [rationalPrintedInequalityCheckProgram,
    sub_nonneg, hcast]

/-- Return the first physically printed inequality violated by a
rational candidate, or `none` when all rows pass. -/
noncomputable def rationalPrintedInequalityOracleProgram :
    Program (List (List ℤ × ℚ) × List ℚ)
      (Option (List ℤ × ℚ))
      Input (optionBitEncoding Row) := by
  let rows := projectFirst Rows QL
  let vector := projectSecond Rows QL
  let checks := (mapFramedList
    rationalPrintedInequalityCheckProgram).comp
      ((attachRetainedToFramedList Row QL).comp
        (rows.fanout vector))
  let falseBit := constant Input boolBitEncoding false
  let index := (firstIndexFramedList boolBitEncoding).comp
    (falseBit.fanout checks)
  exact (selectOptionalFramedList Row).comp
    (index.fanout rows)

/-- The oracle returns the first inequality violated by the candidate, if any. -/
@[simp] theorem rationalPrintedInequalityOracleProgram_run
    (rows : List (List ℤ × ℚ))
    (vector : List ℚ) :
    rationalPrintedInequalityOracleProgram.run
        (rows, vector) =
      rows[(rows.map fun row =>
        rationalPrintedInequalityCheckProgram.run
          (row, vector)).idxOf false]? := by
  simp [rationalPrintedInequalityOracleProgram,
    Function.comp_def]

end SymPlGH.Complexity.Structured
