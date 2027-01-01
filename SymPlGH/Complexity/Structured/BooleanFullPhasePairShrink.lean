module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseAlternatingStep
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivotShrink

/-!
# Physical two-variable shrink for the full-polar packet

In the alternating branch the full-phase packet has zero
pivot-to-remainder crosses. This standard TM2 reshapes its updated
pair cells and deletes the selected two rows, columns, and phase tags.
Successful output has square side two less than the physical input.
Mathematical interpretation as a phase-preserving reduction requires
the alternating/full-polar representation hypotheses.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Encoding.IndexRemoval

/-- The output of a pair shrink: an optional pivot position and the shrunk table. -/
abbrev BooleanFullPhasePairShrinkOutput :=
  Option BooleanMatrixPosition ×
    (BooleanMatrix × List (Fin 4))

/-- The bit encoding of `BooleanFullPhasePairShrinkOutput`. -/
abbrev booleanFullPhasePairShrinkOutputEncoding :
    BitEncoding BooleanFullPhasePairShrinkOutput :=
  prodBitEncoding
    (optionBitEncoding booleanMatrixPositionEncoding)
    (prodBitEncoding booleanMatrixEncoding
      (listBitEncoding phase4BitEncoding))

/-- Total semantic reshaping and two-index deletion. -/
def booleanFullPhasePairShrink
    (input : BooleanFullPhaseStepInput) :
    BooleanFullPhasePairShrinkOutput :=
  let step := booleanFullPhaseStep input
  let pivot := step.1.getD (0, 0)
  let n := input.1.length
  let rows := (List.replicate n n).splitLengths step.2.2.1
  (step.1,
    ((eraseTwo rows pivot.1 pivot.2).map
        (fun row => eraseTwo row pivot.1 pivot.2),
      eraseTwo step.2.1 pivot.1 pivot.2))

/-- Standard TM2 reshaping and deletion from a complete physical
full-phase pair packet. -/
noncomputable def booleanFullPhasePairShrinkProgram :
    Program
      BooleanFullPhaseStepInput
      BooleanFullPhasePairShrinkOutput
      booleanFullPhaseStepInputEncoding
      booleanFullPhasePairShrinkOutputEncoding := by
  let B := boolBitEncoding
  let L := listBitEncoding B
  let F := listBitEncoding phase4BitEncoding
  let X := listBitEncoding
    (prodBitEncoding B B)
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let O := optionBitEncoding P
  let C := prodBitEncoding F (prodBitEncoding L X)
  let I := booleanFullPhaseStepInputEncoding
  let matrix : Program BooleanFullPhaseStepInput
      BooleanMatrix I M := projectFirst M F
  let step := booleanFullPhaseStepProgram
  let selected := (projectFirst O C).comp step
  let tables := (projectSecond O C).comp step
  let unaries :=
    (projectFirst F (prodBitEncoding L X)).comp tables
  let other :=
    (projectSecond F (prodBitEncoding L X)).comp tables
  let flat := (projectFirst L X).comp other
  let pivot := (optionGetD P (0, 0)).comp selected
  let rowLengths := booleanSquareRowLengthsProgram.comp matrix
  let square := (splitLengthsFramedList B).comp
    (rowLengths.fanout flat)
  let noRows := (eraseTwoFramedList L).comp
    (pivot.fanout square)
  let noColumns := retainedWordRow
    (eraseTwoFramedList B) |>.comp
      (pivot.fanout noRows)
  let noPhases := (eraseTwoFramedList phase4BitEncoding).comp
    (pivot.fanout unaries)
  exact (selected.fanout
    (noColumns.fanout noPhases)).transport
      booleanFullPhasePairShrink (fun input => by
        rcases input with ⟨rows, phases⟩
        simp [booleanFullPhasePairShrink,
          selected, tables, unaries, other, flat,
          pivot, rowLengths, square, noRows,
          noColumns, noPhases, matrix, step]
        rcases h : (booleanFullPhaseStep (rows, phases)).1.getD
          (0, 0) with ⟨first, second⟩
        simp [eraseTwoFramedList_run])

/-- The program computes the pair shrink. -/
@[simp] theorem booleanFullPhasePairShrinkProgram_run
    (input : BooleanFullPhaseStepInput) :
    booleanFullPhasePairShrinkProgram.run input =
      booleanFullPhasePairShrink input := rfl

/-- The selected pair is in range, distinct, and has polar entry one. -/
theorem booleanFullPhasePairShrink_selected_sound
    (input : BooleanFullPhaseStepInput)
    (pivot : BooleanMatrixPosition)
    (hresult :
      (booleanFullPhasePairShrink input).1 = some pivot) :
    pivot.1 < input.1.length ∧
      pivot.2 < input.1.length ∧
        pivot.1 < pivot.2 ∧
          booleanMatrixGet input.1 pivot = true := by
  apply booleanFullPhaseStep_selected_sound input pivot
  simpa [booleanFullPhasePairShrink] using hresult

/-- Two in-range pivot tags are removed. -/
theorem booleanFullPhasePairShrink_phaseLength
    (input : BooleanFullPhaseStepInput)
    (pivot : BooleanMatrixPosition)
    (hresult :
      (booleanFullPhasePairShrink input).1 = some pivot) :
    (booleanFullPhasePairShrink input).2.2.length =
      input.1.length - 2 := by
  obtain ⟨hp, hq, hpq, _⟩ :=
    booleanFullPhasePairShrink_selected_sound
      input pivot hresult
  have hdistinct : pivot.1 ≠ pivot.2 := by omega
  have hlen :=
    (booleanFullPhaseStep_outputLengths input).1
  have hpivot :
      (booleanFullPhaseStep input).1.getD (0, 0) =
        pivot := by
    simpa [booleanFullPhasePairShrink] using
      congrArg
        (fun option : Option BooleanMatrixPosition =>
          option.getD (0, 0)) hresult
  simp only [booleanFullPhasePairShrink]
  rw [hpivot]
  rw [length_eraseTwo _ (by omega) (by omega)
    hdistinct]
  rw [hlen]

private theorem fullPhase_squareSplit_row_length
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

/-- A successful full-phase pair shrink is square of side `n−2`. -/
theorem booleanFullPhasePairShrink_matrixShape
    (input : BooleanFullPhaseStepInput)
    (pivot : BooleanMatrixPosition)
    (hresult :
      (booleanFullPhasePairShrink input).1 = some pivot) :
    (booleanFullPhasePairShrink input).2.1.length =
        input.1.length - 2 ∧
      ∀ row ∈ (booleanFullPhasePairShrink input).2.1,
        row.length = input.1.length - 2 := by
  obtain ⟨hp, hq, hpq, _⟩ :=
    booleanFullPhasePairShrink_selected_sound
      input pivot hresult
  have hdistinct : pivot.1 ≠ pivot.2 := by omega
  let n := input.1.length
  let cells := (booleanFullPhaseStep input).2.2.1
  let square :=
    (List.replicate n n).splitLengths cells
  have hcells : cells.length = n * n :=
    (booleanFullPhaseStep_outputLengths input).2.1
  have hsquare : square.length = n := by
    simp [square, n]
  have hpivot :
      (booleanFullPhaseStep input).1.getD (0, 0) =
        pivot := by
    simpa [booleanFullPhasePairShrink] using
      congrArg
        (fun option : Option BooleanMatrixPosition =>
          option.getD (0, 0)) hresult
  have hrows := length_eraseTwo square
    (by omega : pivot.1 < square.length)
    (by omega : pivot.2 < square.length)
    hdistinct
  rw [hsquare] at hrows
  constructor
  · simp only [booleanFullPhasePairShrink]
    rw [hpivot]
    change ((eraseTwo square pivot.1 pivot.2).map
      (fun row => eraseTwo row pivot.1 pivot.2)).length = _
    simpa [n] using hrows
  · intro row hrow
    simp only [booleanFullPhasePairShrink] at hrow
    rw [hpivot] at hrow
    change row ∈
      (eraseTwo square pivot.1 pivot.2).map
        (fun original =>
          eraseTwo original pivot.1 pivot.2) at hrow
    obtain ⟨original, horiginal, rfl⟩ :=
      List.mem_map.mp hrow
    have hinSquare : original ∈ square :=
      eraseTwo_subset square pivot.1 pivot.2 horiginal
    have hlength := fullPhase_squareSplit_row_length
      cells n hcells original hinSquare
    have hp' : pivot.1 < original.length := by omega
    have hq' : pivot.2 < original.length := by omega
    have hdrop := length_eraseTwo original
      hp' hq' hdistinct
    rw [hlength] at hdrop
    simpa [n] using hdrop

end SymPlGH.Complexity.Structured
