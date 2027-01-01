module

public import SymPlGH.Complexity.Structured.BooleanAlternatingPivotStep
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.IndexRemovalTwo
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physically shrink one Boolean pivot table

The checked one-pivot program emits the full transformed square matrix
in row-major order and updated basis/phase records. This module splits
the matrix by its physically counted row length, removes the two pivot
rows and columns, and removes the corresponding phase entries. Every
operation is a standard TM2 program on actual framed data. The result
is guarded by the pivot option; a no-pivot result has auxiliary tables
whose values should not be used as a reduced form.

The next recursive iteration needs a maintained relation between the
shrunk table and the original basis, plus a bound on the complete
intermediate state. Neither is asserted here.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Encoding.IndexRemoval

/-- A selected pivot and the smaller matrix/phase tables. -/
abbrev BooleanPivotShrinkOutput :=
  Option BooleanMatrixPosition × (BooleanMatrix × List Bool)

/-- The bit encoding of `BooleanPivotShrinkOutput`. -/
abbrev booleanPivotShrinkOutputEncoding :
    BitEncoding BooleanPivotShrinkOutput :=
  prodBitEncoding
    (optionBitEncoding booleanMatrixPositionEncoding)
    (prodBitEncoding booleanMatrixEncoding
      (listBitEncoding boolBitEncoding))

/-- Semantic one-pivot table deletion, total on malformed inputs. -/
def booleanPivotShrink
    (input : BooleanPivotStepInput) :
    BooleanPivotShrinkOutput :=
  let step := booleanPivotStep input
  let pivot := step.1.getD (0, 0)
  let n := input.1.length
  let rows := (List.replicate n n).splitLengths step.2.1
  (step.1,
    ((eraseTwo rows pivot.1 pivot.2).map
      (fun row => eraseTwo row pivot.1 pivot.2),
     eraseTwo (step.2.2.map Prod.snd)
       pivot.1 pivot.2))

/-- One physical row length for every actual matrix row. -/
noncomputable def booleanSquareRowLengthsProgram :
    Program BooleanMatrix (List ℕ)
      booleanMatrixEncoding
      (listBitEncoding natBitEncoding) := by
  let N := natBitEncoding
  let L := listBitEncoding N
  let rowEncoding := listBitEncoding boolBitEncoding
  let dimension := lengthFramedList rowEncoding
  let indices := booleanMatrixRowIndicesProgram
  exact (retainedWordRow (projectFirst N N)).comp
    (dimension.fanout indices)

/-- The program lists `n` copies of `n` for an `n`-row matrix. -/
@[simp] theorem booleanSquareRowLengthsProgram_run
    (matrix : BooleanMatrix) :
    booleanSquareRowLengthsProgram.run matrix =
      List.replicate matrix.length matrix.length := by
  simp [booleanSquareRowLengthsProgram]

/-- Costed reconstruction of a nested square matrix from the checked
row-major pivot output, followed by pivot-row/column deletion. -/
noncomputable def booleanPivotShrinkProgram :
    Program BooleanPivotStepInput BooleanPivotShrinkOutput
      booleanPivotStepInputEncoding
      booleanPivotShrinkOutputEncoding := by
  let B := boolBitEncoding
  let L := listBitEncoding B
  let N := listBitEncoding natBitEncoding
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let Q := listBitEncoding booleanPivotBasisPhaseEncoding
  let C := prodBitEncoding L Q
  let O := optionBitEncoding P
  let I := booleanPivotStepInputEncoding
  let matrix : Program BooleanPivotStepInput BooleanMatrix
      I M := projectFirst M L
  let step := booleanPivotStepProgram
  let selected := (projectFirst O C).comp step
  let tables := (projectSecond O C).comp step
  let flat := (projectFirst L Q).comp tables
  let basisPhases := (projectSecond L Q).comp tables
  let pivot := (optionGetD P (0, 0)).comp selected
  let rowLengths := booleanSquareRowLengthsProgram.comp matrix
  let square := (splitLengthsFramedList B).comp
    (rowLengths.fanout flat)
  let noRows := (eraseTwoFramedList L).comp
    (pivot.fanout square)
  let noColumns := retainedWordRow
    (eraseTwoFramedList B) |>.comp
      (pivot.fanout noRows)
  let phaseBits := (mapFramedList
    (projectSecond (prodBitEncoding B B) B)).comp
      basisPhases
  let noPhase := (eraseTwoFramedList B).comp
    (pivot.fanout phaseBits)
  exact (selected.fanout
    (noColumns.fanout noPhase)).transport
      booleanPivotShrink (fun input => by
        rcases input with ⟨rows, phases⟩
        simp [booleanPivotShrink, selected, tables,
          flat, basisPhases, pivot, rowLengths,
          square, noRows, noColumns, phaseBits,
          noPhase, matrix, step]
        rcases h : (booleanPivotStep (rows, phases)).1.getD
          (0, 0) with ⟨first, second⟩
        simp [eraseTwoFramedList_run]
        rfl)

/-- The program computes the shrunk table after one pivot. -/
@[simp] theorem booleanPivotShrinkProgram_run
    (input : BooleanPivotStepInput) :
    booleanPivotShrinkProgram.run input =
      booleanPivotShrink input := rfl

end SymPlGH.Complexity.Structured
