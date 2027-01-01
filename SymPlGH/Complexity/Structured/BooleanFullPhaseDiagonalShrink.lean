module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseDiagonalStep
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivotShrink

/-!
# Physically shrink a full-polar diagonal pivot

After a selected diagonal-one pivot, this standard TM2 reconstructs
the row-major updated matrix and deletes the pivot row, column, and
unary tag. A successful result is square of side one less than the
original physical row count. The `Option` pivot guards the malformed
or no-pivot auxiliary output.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The output of a diagonal shrink: an optional pivot position and the shrunk table. -/
abbrev BooleanFullDiagonalShrinkOutput :=
  Option BooleanMatrixPosition ×
    (BooleanMatrix × List (Fin 4))

/-- The bit encoding of `BooleanFullDiagonalShrinkOutput`. -/
abbrev booleanFullDiagonalShrinkOutputEncoding :
    BitEncoding BooleanFullDiagonalShrinkOutput :=
  prodBitEncoding
    (optionBitEncoding booleanMatrixPositionEncoding)
    (prodBitEncoding booleanMatrixEncoding
      (listBitEncoding phase4BitEncoding))

/-- Total semantic table reshaping and pivot deletion. -/
def booleanFullDiagonalShrink
    (input : BooleanFullDiagonalStepInput) :
    BooleanFullDiagonalShrinkOutput :=
  let step := booleanFullDiagonalStep input
  let pivot := (step.1.getD (0, 0)).1
  let n := input.1.length
  let rows := (List.replicate n n).splitLengths step.2.2
  (step.1,
    ((rows.eraseIdx pivot).map
        (fun row => row.eraseIdx pivot),
      step.2.1.eraseIdx pivot))

/-- Source-paid reconstruction of a full-polar square table and
deletion of one row, column, and phase tag. -/
noncomputable def booleanFullDiagonalShrinkProgram :
    Program
      BooleanFullDiagonalStepInput
      BooleanFullDiagonalShrinkOutput
      booleanFullDiagonalStepInputEncoding
      booleanFullDiagonalShrinkOutputEncoding := by
  let B := boolBitEncoding
  let L := listBitEncoding B
  let F := listBitEncoding phase4BitEncoding
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let O := optionBitEncoding P
  let I := booleanFullDiagonalStepInputEncoding
  let C := prodBitEncoding F L
  let matrix : Program BooleanFullDiagonalStepInput
      BooleanMatrix I M := projectFirst M F
  let step := booleanFullDiagonalStepProgram
  let selected := (projectFirst O C).comp step
  let tables := (projectSecond O C).comp step
  let unaries := (projectFirst F L).comp tables
  let flat := (projectSecond F L).comp tables
  let position := (optionGetD P (0, 0)).comp selected
  let pivot := (projectFirst natBitEncoding
    natBitEncoding).comp position
  let rowLengths := booleanSquareRowLengthsProgram.comp matrix
  let square := (splitLengthsFramedList B).comp
    (rowLengths.fanout flat)
  let noRows := (eraseFramedList L).comp
    (pivot.fanout square)
  let columns := retainedWordRow (eraseFramedList B) |>.comp
    (pivot.fanout noRows)
  let noPhases := (eraseFramedList phase4BitEncoding).comp
    (pivot.fanout unaries)
  exact (selected.fanout
    (columns.fanout noPhases)).transport
      booleanFullDiagonalShrink (fun input => by
        rcases input with ⟨rows, phases⟩
        simp [booleanFullDiagonalShrink, selected,
          tables, unaries, flat, position, pivot,
          rowLengths, square, noRows, columns,
          noPhases, matrix, step])

/-- The program computes the diagonal shrink. -/
@[simp] theorem booleanFullDiagonalShrinkProgram_run
    (input : BooleanFullDiagonalStepInput) :
    booleanFullDiagonalShrinkProgram.run input =
      booleanFullDiagonalShrink input := rfl

/-- A successful shrink still reports a certified in-range
diagonal-one pivot. -/
theorem booleanFullDiagonalShrink_selected_sound
    (input : BooleanFullDiagonalStepInput)
    (position : BooleanMatrixPosition)
    (hresult : (booleanFullDiagonalShrink input).1 =
      some position) :
    ∃ i < input.1.length,
      position = (i, i) ∧
        booleanMatrixGet input.1 (i, i) = true := by
  apply booleanFullDiagonalStep_selected_sound input
    position
  simpa [booleanFullDiagonalShrink] using hresult

/-- A successful shrink has one fewer unary tag. -/
theorem booleanFullDiagonalShrink_phaseLength
    (input : BooleanFullDiagonalStepInput)
    (position : BooleanMatrixPosition)
    (hresult : (booleanFullDiagonalShrink input).1 =
      some position) :
    (booleanFullDiagonalShrink input).2.2.length =
      input.1.length - 1 := by
  obtain ⟨i, hi, rfl, _⟩ :=
    booleanFullDiagonalShrink_selected_sound
      input position hresult
  have hpivot :
      ((booleanFullDiagonalStep input).1.getD
        (0, 0)).1 = i := by
    simpa [booleanFullDiagonalShrink] using
      congrArg
        (fun option : Option BooleanMatrixPosition =>
          (option.getD (0, 0)).1) hresult
  simp only [booleanFullDiagonalShrink]
  rw [hpivot]
  have hlen :=
    (booleanFullDiagonalStep_outputLengths input).1
  rw [List.length_eraseIdx_of_lt (by omega)]
  omega

private theorem diagonal_squareSplit_row_length
    (cells : List Bool) (dimension : ℕ)
    (hlength : cells.length = dimension * dimension)
    (row : List Bool)
    (hrow : row ∈
      (List.replicate dimension dimension).splitLengths cells) :
    row.length = dimension := by
  have hsum :
      (List.replicate dimension dimension).sum ≤
        cells.length := by
    simp [hlength]
  have hmap := List.map_splitLengths_length
    cells (List.replicate dimension dimension) hsum
  have hmem : row.length ∈
      ((List.replicate dimension dimension).splitLengths
        cells).map List.length :=
    List.mem_map.mpr ⟨row, hrow, rfl⟩
  rw [hmap] at hmem
  exact (List.mem_replicate.mp hmem).2

/-- A successful diagonal shrink is square of side `n−1`. -/
theorem booleanFullDiagonalShrink_matrixShape
    (input : BooleanFullDiagonalStepInput)
    (position : BooleanMatrixPosition)
    (hresult : (booleanFullDiagonalShrink input).1 =
      some position) :
    (booleanFullDiagonalShrink input).2.1.length =
        input.1.length - 1 ∧
      ∀ row ∈ (booleanFullDiagonalShrink input).2.1,
        row.length = input.1.length - 1 := by
  obtain ⟨i, hi, rfl, _⟩ :=
    booleanFullDiagonalShrink_selected_sound
      input position hresult
  let n := input.1.length
  let cells := (booleanFullDiagonalStep input).2.2
  let square :=
    (List.replicate n n).splitLengths cells
  have hcells : cells.length = n * n :=
    (booleanFullDiagonalStep_outputLengths input).2
  have hsquare : square.length = n := by
    simp [square, n]
  have hpivot :
      ((booleanFullDiagonalStep input).1.getD
        (0, 0)).1 = i := by
    simpa [booleanFullDiagonalShrink] using
      congrArg
        (fun option : Option BooleanMatrixPosition =>
          (option.getD (0, 0)).1) hresult
  have hrows : (square.eraseIdx i).length = n - 1 := by
    rw [List.length_eraseIdx_of_lt (by omega)]
    rw [hsquare]
  constructor
  · simp only [booleanFullDiagonalShrink]
    rw [hpivot]
    change ((square.eraseIdx i).map
      (fun row => row.eraseIdx i)).length = _
    simpa [n] using hrows
  · intro row hrow
    simp only [booleanFullDiagonalShrink] at hrow
    rw [hpivot] at hrow
    change row ∈
      (square.eraseIdx i).map
        (fun original => original.eraseIdx i) at hrow
    obtain ⟨original, horiginal, rfl⟩ :=
      List.mem_map.mp hrow
    have hinSquare : original ∈ square :=
      List.eraseIdx_subset horiginal
    have hlength := diagonal_squareSplit_row_length
      cells n hcells original hinSquare
    have hi' : i < original.length := by omega
    have hdrop := List.length_eraseIdx_of_lt hi'
    rw [hlength] at hdrop
    simpa [n] using hdrop

end SymPlGH.Complexity.Structured
