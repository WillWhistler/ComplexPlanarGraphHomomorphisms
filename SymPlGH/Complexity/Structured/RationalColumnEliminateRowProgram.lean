module

public import SymPlGH.Complexity.Structured.RationalColumnPivotNormalizeProgram

/-!
# Source-paid elimination of one rational column entry

Given a unit pivot at a supplied source row, this program reads one
target entry, negates it and adds that multiple of the source row to
the target. The physical matrix and target-row frames pay for the
output. The zero-cell theorem requires an actual target coordinate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalColumnEliminateRowProgram.Q := ratBitEncoding
open RationalColumnEliminateRowProgram
abbrev RationalColumnEliminateRowProgram.QL := listBitEncoding Q
abbrev RationalColumnEliminateRowProgram.QLL := listBitEncoding QL
abbrev RationalColumnEliminateRowProgram.N := natBitEncoding
abbrev RationalColumnEliminateRowProgram.Control := prodBitEncoding (prodBitEncoding N N) N
abbrev RationalColumnEliminateRowProgram.Input := prodBitEncoding Control QLL

/-- One source-paid target-row elimination pass. The source and target
indices are total numeric inputs; semantic invariance uses distinct
in-range indices. -/
noncomputable def rationalColumnEliminateRowProgram :
    Program (((ℕ × ℕ) × ℕ) × List (List ℚ))
      (List (List ℚ)) Input QLL := by
  let control := projectFirst Control QLL
  let rows := projectSecond Control QLL
  let pair := (projectFirst (prodBitEncoding N N) N).comp
    control
  let column := (projectFirst N N).comp pair
  let source := (projectSecond N N).comp pair
  let target := (projectSecond (prodBitEncoding N N) N).comp
    control
  let targetRow := (selectFramedListGetD QL []).comp
    (target.fanout rows)
  let entry := (selectFramedListGetD Q 0).comp
    (column.fanout targetRow)
  let scalar := rationalNegation.comp entry
  exact rationalMatrixAddRowProgram.comp
    (((scalar.fanout source).fanout target).fanout rows)

/-- The program adds the negated target entry in the column times the source row to the target row. -/
@[simp] theorem rationalColumnEliminateRowProgram_run
    (column source target : ℕ)
    (rows : List (List ℚ)) :
    rationalColumnEliminateRowProgram.run
        (((column, source), target), rows) =
      rationalMatrixAddRowProgram.run
        (((-rationalRowCoordinate
          (rows[target]?.getD []) column, source), target),
          rows) := by
  simp [rationalColumnEliminateRowProgram,
    rationalRowCoordinate]

/-- Column elimination preserves the number of rows. -/
theorem rationalColumnEliminateRowProgram_length
    (column source target : ℕ)
    (rows : List (List ℚ)) :
    (rationalColumnEliminateRowProgram.run
      (((column, source), target), rows)).length =
        rows.length := by
  rw [rationalColumnEliminateRowProgram_run]
  exact rationalMatrixAddRowProgram_length _ _ _ _

/-- A one-target elimination leaves every other physical row
unchanged, including the source pivot row when indices differ. -/
theorem rationalColumnEliminateRowProgram_other_row
    (column source target row : ℕ)
    (rows : List (List ℚ))
    (hrow : row < rows.length)
    (hne : row ≠ target) :
    (rationalColumnEliminateRowProgram.run
      (((column, source), target), rows))[row]?.getD [] =
        rows[row]?.getD [] := by
  rw [rationalColumnEliminateRowProgram_run,
    rationalMatrixAddRowProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem hrow]
  simp [hne]

end SymPlGH.Complexity.Structured
