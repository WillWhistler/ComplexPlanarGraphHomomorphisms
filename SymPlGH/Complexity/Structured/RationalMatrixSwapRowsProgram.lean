module

public import SymPlGH.Complexity.Structured.RationalMatrixScaleRowProgram

/-!
# Source-paid rational matrix row swap

Two source rows are selected from the physical framed matrix. An
indexed pass substitutes them at the two requested positions. The
program is total when indices coincide or lie outside the matrix.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixSwapRowsProgram.QL := listBitEncoding ratBitEncoding
open RationalMatrixSwapRowsProgram
abbrev RationalMatrixSwapRowsProgram.QLL := listBitEncoding QL
abbrev RationalMatrixSwapRowsProgram.N := natBitEncoding
abbrev RationalMatrixSwapRowsProgram.Indices := prodBitEncoding N N
abbrev RationalMatrixSwapRowsProgram.Rows := prodBitEncoding QL QL
abbrev RationalMatrixSwapRowsProgram.Retained := prodBitEncoding Indices Rows
abbrev RationalMatrixSwapRowsProgram.IndexedRow := prodBitEncoding N QL
abbrev RationalMatrixSwapRowsProgram.CellInput := prodBitEncoding Retained IndexedRow
abbrev RationalMatrixSwapRowsProgram.Input := prodBitEncoding Indices QLL

/-- Replace the two selected physical positions with each other's
source row, leaving all other rows unchanged. -/
noncomputable def rationalMatrixSwapRowsCellProgram :
    Program (((ℕ × ℕ) × (List ℚ × List ℚ)) ×
      (ℕ × List ℚ)) (List ℚ) CellInput QL := by
  let retained := projectFirst Retained IndexedRow
  let indexed := projectSecond Retained IndexedRow
  let indices := (projectFirst Indices Rows).comp retained
  let sourceRows := (projectSecond Indices Rows).comp retained
  let firstIndex := (projectFirst N N).comp indices
  let secondIndex := (projectSecond N N).comp indices
  let firstRow := (projectFirst QL QL).comp sourceRows
  let secondRow := (projectSecond QL QL).comp sourceRows
  let index := (projectFirst N QL).comp indexed
  let row := (projectSecond N QL).comp indexed
  let isFirst := equal.comp (index.fanout firstIndex)
  let isSecond := equal.comp (index.fanout secondIndex)
  let afterSecond := (selectByBool QL).comp
    (isSecond.fanout (firstRow.fanout row))
  exact (selectByBool QL).comp
    (isFirst.fanout (secondRow.fanout afterSecond))

/-- The cell program substitutes the two rows at their exchanged positions and keeps other rows. -/
@[simp] theorem rationalMatrixSwapRowsCellProgram_run
    (firstIndex secondIndex index : ℕ)
    (firstRow secondRow row : List ℚ) :
    rationalMatrixSwapRowsCellProgram.run
        (((firstIndex, secondIndex), (firstRow, secondRow)),
          (index, row)) =
      if index = firstIndex then secondRow
      else if index = secondIndex then firstRow
      else row := by
  simp [rationalMatrixSwapRowsCellProgram]

/-- Swap two rows in one physical framed scan. Out-of-range selected
rows default to the empty row and never occupy an output position. -/
noncomputable def rationalMatrixSwapRowsProgram :
    Program ((ℕ × ℕ) × List (List ℚ))
      (List (List ℚ)) Input QLL := by
  let indices := projectFirst Indices QLL
  let rows := projectSecond Indices QLL
  let firstIndex := (projectFirst N N).comp indices
  let secondIndex := (projectSecond N N).comp indices
  let firstRow := (selectFramedListGetD QL []).comp
    (firstIndex.fanout rows)
  let secondRow := (selectFramedListGetD QL []).comp
    (secondIndex.fanout rows)
  let retained := indices.fanout (firstRow.fanout secondRow)
  exact (indexedRetainedWordRow
    rationalMatrixSwapRowsCellProgram).comp
      (retained.fanout rows)

/-- The program swaps the two given rows of the matrix. -/
@[simp] theorem rationalMatrixSwapRowsProgram_run
    (firstIndex secondIndex : ℕ)
    (rows : List (List ℚ)) :
    rationalMatrixSwapRowsProgram.run
        ((firstIndex, secondIndex), rows) =
      rows.mapIdx fun index row =>
        if index = firstIndex then
          rows[secondIndex]?.getD []
        else if index = secondIndex then
          rows[firstIndex]?.getD []
        else row := by
  simp [rationalMatrixSwapRowsProgram]

/-- Row swapping preserves the number of rows. -/
theorem rationalMatrixSwapRowsProgram_length
    (firstIndex secondIndex : ℕ)
    (rows : List (List ℚ)) :
    (rationalMatrixSwapRowsProgram.run
      ((firstIndex, secondIndex), rows)).length =
        rows.length := by
  simp

end SymPlGH.Complexity.Structured
