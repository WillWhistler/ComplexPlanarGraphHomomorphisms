module

public import SymPlGH.Complexity.Structured.RationalRowOperationProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Source-paid rational matrix row addition

One matrix row is selected by a binary source index. The physical
matrix row frames drive an indexed map; only the requested target
frame receives `target + scalar • source`. Missing source rows and
source coordinates are interpreted as zero, so the program is total
on arbitrary framed matrices.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixAddRowProgram.Q := ratBitEncoding
open RationalMatrixAddRowProgram
abbrev RationalMatrixAddRowProgram.QL := listBitEncoding Q
abbrev RationalMatrixAddRowProgram.QLL := listBitEncoding QL
abbrev RationalMatrixAddRowProgram.N := natBitEncoding
abbrev RationalMatrixAddRowProgram.SourceData := prodBitEncoding Q QL
abbrev RationalMatrixAddRowProgram.Retained := prodBitEncoding SourceData N
abbrev RationalMatrixAddRowProgram.IndexedRow := prodBitEncoding N QL
abbrev RationalMatrixAddRowProgram.CellInput := prodBitEncoding Retained IndexedRow
abbrev RationalMatrixAddRowProgram.Control := prodBitEncoding (prodBitEncoding Q N) N
abbrev RationalMatrixAddRowProgram.Input := prodBitEncoding Control QLL

/-- Update one indexed matrix row if its physical index matches the
target. Both candidate rows are built from audited arithmetic
programs before the Boolean selector chooses the output. -/
noncomputable def rationalMatrixAddRowCellProgram :
    Program (((ℚ × List ℚ) × ℕ) × (ℕ × List ℚ))
      (List ℚ) CellInput QL := by
  let retained := projectFirst Retained IndexedRow
  let indexed := projectSecond Retained IndexedRow
  let source := (projectFirst SourceData N).comp retained
  let targetIndex := (projectSecond SourceData N).comp retained
  let index := (projectFirst N QL).comp indexed
  let row := (projectSecond N QL).comp indexed
  let chosen := equal.comp (index.fanout targetIndex)
  let updated := rationalListAxpyProgram.comp
    (source.fanout row)
  exact (selectByBool QL).comp
    (chosen.fanout (updated.fanout row))

/-- The cell program adds the scalar times the source row at the target index and keeps other rows. -/
@[simp] theorem rationalMatrixAddRowCellProgram_run
    (scalar : ℚ) (source : List ℚ)
    (targetIndex index : ℕ) (row : List ℚ) :
    rationalMatrixAddRowCellProgram.run
        (((scalar, source), targetIndex), (index, row)) =
      if index = targetIndex then
        rationalListAxpyProgram.run ((scalar, source), row)
      else row := by
  simp [rationalMatrixAddRowCellProgram]

/-- One complete row-addition pass over a physical framed matrix.
The binary indices choose rows but do not control output length. -/
noncomputable def rationalMatrixAddRowProgram :
    Program (((ℚ × ℕ) × ℕ) × List (List ℚ))
      (List (List ℚ)) Input QLL := by
  let control := projectFirst Control QLL
  let rows := projectSecond Control QLL
  let scalarSource := (projectFirst (prodBitEncoding Q N) N).comp control
  let scalar := (projectFirst Q N).comp scalarSource
  let sourceIndex := (projectSecond Q N).comp scalarSource
  let targetIndex := (projectSecond (prodBitEncoding Q N) N).comp control
  let sourceRow := (selectFramedListGetD QL []).comp
    (sourceIndex.fanout rows)
  let retained := (scalar.fanout sourceRow).fanout targetIndex
  exact (indexedRetainedWordRow
    rationalMatrixAddRowCellProgram).comp
      (retained.fanout rows)

/-- The program adds the scalar times the source row to the target row. -/
@[simp] theorem rationalMatrixAddRowProgram_run
    (scalar : ℚ) (sourceIndex targetIndex : ℕ)
    (rows : List (List ℚ)) :
    rationalMatrixAddRowProgram.run
        (((scalar, sourceIndex), targetIndex), rows) =
      rows.mapIdx fun index row =>
        if index = targetIndex then
          rationalListAxpyProgram.run
            ((scalar, rows[sourceIndex]?.getD []), row)
        else row := by
  simp [rationalMatrixAddRowProgram]

/-- Row addition preserves the number of rows. -/
theorem rationalMatrixAddRowProgram_length
    (scalar : ℚ) (sourceIndex targetIndex : ℕ)
    (rows : List (List ℚ)) :
    (rationalMatrixAddRowProgram.run
      (((scalar, sourceIndex), targetIndex), rows)).length =
        rows.length := by
  simp

end SymPlGH.Complexity.Structured
