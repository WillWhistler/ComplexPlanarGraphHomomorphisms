module

public import SymPlGH.Complexity.Structured.RationalMatrixAddRowProgram

/-!
# Source-paid rational matrix row scaling

An indexed physical matrix scan multiplies one selected row by a
supplied rational scalar. The program is total for zero scalars and
out-of-range target indices; the semantic solution theorem requires
a nonzero scalar.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixScaleRowProgram.Q := ratBitEncoding
open RationalMatrixScaleRowProgram
abbrev RationalMatrixScaleRowProgram.QL := listBitEncoding Q
abbrev RationalMatrixScaleRowProgram.QLL := listBitEncoding QL
abbrev RationalMatrixScaleRowProgram.N := natBitEncoding
abbrev RationalMatrixScaleRowProgram.Control := prodBitEncoding Q N
abbrev RationalMatrixScaleRowProgram.IndexedRow := prodBitEncoding N QL
abbrev RationalMatrixScaleRowProgram.CellInput := prodBitEncoding Control IndexedRow
abbrev RationalMatrixScaleRowProgram.Input := prodBitEncoding Control QLL

/-- The polynomial-time program sending `((scalar, targetIndex), (index, row))` to `if index =
    targetIndex then row.map (scalar * ·) else row`. -/
noncomputable def rationalMatrixScaleRowCellProgram :
    Program ((ℚ × ℕ) × (ℕ × List ℚ))
      (List ℚ) CellInput QL := by
  let control := projectFirst Control IndexedRow
  let indexed := projectSecond Control IndexedRow
  let scalar := (projectFirst Q N).comp control
  let targetIndex := (projectSecond Q N).comp control
  let index := (projectFirst N QL).comp indexed
  let row := (projectSecond N QL).comp indexed
  let chosen := equal.comp (index.fanout targetIndex)
  let scaled := rationalListScaleProgram.comp
    (scalar.fanout row)
  exact (selectByBool QL).comp
    (chosen.fanout (scaled.fanout row))

/-- The cell program scales the row at the target index and keeps other rows. -/
@[simp] theorem rationalMatrixScaleRowCellProgram_run
    (scalar : ℚ) (targetIndex index : ℕ)
    (row : List ℚ) :
    rationalMatrixScaleRowCellProgram.run
        ((scalar, targetIndex), (index, row)) =
      if index = targetIndex then row.map (scalar * ·)
      else row := by
  simp [rationalMatrixScaleRowCellProgram]

/-- The matrix frames pay for one pass and determine the number of
output rows. -/
noncomputable def rationalMatrixScaleRowProgram :
    Program ((ℚ × ℕ) × List (List ℚ))
      (List (List ℚ)) Input QLL :=
  indexedRetainedWordRow rationalMatrixScaleRowCellProgram

/-- The program multiplies the target row by the scalar. -/
@[simp] theorem rationalMatrixScaleRowProgram_run
    (scalar : ℚ) (targetIndex : ℕ)
    (rows : List (List ℚ)) :
    rationalMatrixScaleRowProgram.run
        ((scalar, targetIndex), rows) =
      rows.mapIdx fun index row =>
        if index = targetIndex then row.map (scalar * ·)
        else row := by
  simp [rationalMatrixScaleRowProgram]

/-- Row scaling preserves the number of rows. -/
theorem rationalMatrixScaleRowProgram_length
    (scalar : ℚ) (targetIndex : ℕ)
    (rows : List (List ℚ)) :
    (rationalMatrixScaleRowProgram.run
      ((scalar, targetIndex), rows)).length = rows.length := by
  simp

end SymPlGH.Complexity.Structured
