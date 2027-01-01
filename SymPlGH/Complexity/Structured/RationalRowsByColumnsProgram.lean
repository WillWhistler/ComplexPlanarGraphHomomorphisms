module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram

/-!
# Rational row-by-column products

The right-hand matrix is supplied as physically framed columns. The
standard-TM2 program forms every rational dot product, producing the
matrix product in row order. A missing entry contributes zero.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalRowsByColumnsProgram.Q := ratBitEncoding
open RationalRowsByColumnsProgram
abbrev RationalRowsByColumnsProgram.QL := listBitEncoding Q
abbrev RationalRowsByColumnsProgram.QLL := listBitEncoding QL

/-- Multiply one rational row by a framed list of right-hand columns. -/
noncomputable def rationalRowByColumnsProgram :
    Program (List ℚ × List (List ℚ)) (List ℚ)
      (prodBitEncoding QL QLL) QL :=
  retainedWordRow rationalDotProductProgram

/-- The program computes the dot product of the row with every column. -/
@[simp] theorem rationalRowByColumnsProgram_run
    (row : List ℚ) (columns : List (List ℚ)) :
    rationalRowByColumnsProgram.run (row, columns) =
      columns.map fun column =>
        rationalDotProductProgram.run (row, column) := rfl

/-- Multiply every rational row by the same framed list of columns. -/
noncomputable def rationalRowsByColumnsProgram :
    Program (List (List ℚ) × List (List ℚ))
      (List (List ℚ))
      (prodBitEncoding QLL QLL) QLL :=
  (retainedWordRow
    (rationalRowByColumnsProgram.comp
      (swapProduct QLL QL))).comp
    (swapProduct QLL QLL)

/-- The program computes the matrix product of the rows with the given columns. -/
@[simp] theorem rationalRowsByColumnsProgram_run
    (rows columns : List (List ℚ)) :
    rationalRowsByColumnsProgram.run (rows, columns) =
      rows.map fun row =>
        rationalRowByColumnsProgram.run (row, columns) := by
  simp [rationalRowsByColumnsProgram]

end SymPlGH.Complexity.Structured
