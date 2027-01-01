module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseDiagonalSearch
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivotStep

/-!
# Complete source-paid diagonal full-phase pivot step

The program searches every diagonal cell generated from physical
matrix rows, then emits all updated unary tags and full polar cells.
The selected pivot is optional; auxiliary tables from the `none`
branch have no reduced-form interpretation. This is one standard
polynomial-time TM2 step, with no recursive cost claim.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The input of a diagonal step: a matrix and the phase tags. -/
abbrev BooleanFullDiagonalStepInput :=
  BooleanMatrix × List (Fin 4)

/-- The bit encoding of `BooleanFullDiagonalStepInput`. -/
abbrev booleanFullDiagonalStepInputEncoding :
    BitEncoding BooleanFullDiagonalStepInput :=
  prodBitEncoding booleanMatrixEncoding
    (listBitEncoding phase4BitEncoding)

/-- The output of a diagonal step: an optional pivot position, the emitted tags and the remaining
    table. -/
abbrev BooleanFullDiagonalStepOutput :=
  Option BooleanMatrixPosition ×
    (List (Fin 4) × List Bool)

/-- The bit encoding of `BooleanFullDiagonalStepOutput`. -/
abbrev booleanFullDiagonalStepOutputEncoding :
    BitEncoding BooleanFullDiagonalStepOutput :=
  prodBitEncoding
    (optionBitEncoding booleanMatrixPositionEncoding)
    (prodBitEncoding
      (listBitEncoding phase4BitEncoding)
      (listBitEncoding boolBitEncoding))

/-- Semantic full diagonal step, total on malformed tables. -/
def booleanFullDiagonalStep
    (input : BooleanFullDiagonalStepInput) :
    BooleanFullDiagonalStepOutput :=
  let matrix := input.1
  let phases := input.2
  let selected := booleanFirstPivot matrix
    (booleanDiagonalPositions matrix)
  let context : BooleanFullDiagonalContext :=
    (((selected.getD (0, 0)).1, matrix), phases)
  (selected,
    ((List.range matrix.length).map
        (booleanFullDiagonalUnary context),
      (booleanAllPositions matrix).map
        (booleanFullDiagonalCell context)))

/-- Complete one-variable pivot packet as a standard TM2. The
matrix row frames pay for every unary and cell request. -/
noncomputable def booleanFullDiagonalStepProgram :
    Program
      BooleanFullDiagonalStepInput
      BooleanFullDiagonalStepOutput
      booleanFullDiagonalStepInputEncoding
      booleanFullDiagonalStepOutputEncoding := by
  let M := booleanMatrixEncoding
  let F := listBitEncoding phase4BitEncoding
  let P := booleanMatrixPositionEncoding
  let O := optionBitEncoding P
  let U := listBitEncoding phase4BitEncoding
  let R := listBitEncoding boolBitEncoding
  let I := booleanFullDiagonalStepInputEncoding
  let matrix : Program BooleanFullDiagonalStepInput
      BooleanMatrix I M := projectFirst M F
  let phases : Program BooleanFullDiagonalStepInput
      (List (Fin 4)) I F := projectSecond M F
  let selected := booleanCompleteDiagonalSearchProgram.comp
    matrix
  let position := (optionGetD P (0, 0)).comp selected
  let pivot := (projectFirst natBitEncoding
    natBitEncoding).comp position
  let context := (pivot.fanout matrix).fanout phases
  let indices := booleanMatrixRowIndicesProgram.comp matrix
  let positions := booleanAllPositionsProgram.comp matrix
  let unaries := booleanFullDiagonalUnariesProgram.comp
    (context.fanout indices)
  let cells := booleanFullDiagonalCellsProgram.comp
    (context.fanout positions)
  exact (selected.fanout (unaries.fanout cells)).transport
    booleanFullDiagonalStep (fun input => by
      rcases input with ⟨rows, values⟩
      simp [booleanFullDiagonalStep, selected, position,
        pivot, context, indices, positions,
        unaries, cells, matrix, phases])

/-- The program computes one diagonal full-phase pivot step. -/
@[simp] theorem booleanFullDiagonalStepProgram_run
    (input : BooleanFullDiagonalStepInput) :
    booleanFullDiagonalStepProgram.run input =
      booleanFullDiagonalStep input := rfl

/-- A successful step reports an in-range diagonal-one cell. -/
theorem booleanFullDiagonalStep_selected_sound
    (input : BooleanFullDiagonalStepInput)
    (position : BooleanMatrixPosition)
    (hresult : (booleanFullDiagonalStep input).1 =
      some position) :
    ∃ i < input.1.length,
      position = (i, i) ∧
        booleanMatrixGet input.1 (i, i) = true := by
  apply booleanCompleteDiagonalSearch_sound input.1
    position
  simpa [booleanFullDiagonalStep] using hresult

/-- Output lengths are determined by the physical row count. -/
theorem booleanFullDiagonalStep_outputLengths
    (input : BooleanFullDiagonalStepInput) :
    (booleanFullDiagonalStep input).2.1.length =
        input.1.length ∧
      (booleanFullDiagonalStep input).2.2.length =
        input.1.length * input.1.length := by
  simp [booleanFullDiagonalStep]

/-- Under a successful pivot the output tables are precisely the
local full-phase diagonal updates at that pivot. -/
theorem booleanFullDiagonalStep_selected_tables
    (input : BooleanFullDiagonalStepInput)
    (position : BooleanMatrixPosition)
    (hresult : (booleanFullDiagonalStep input).1 =
      some position) :
    let context : BooleanFullDiagonalContext :=
      ((position.1, input.1), input.2)
    (booleanFullDiagonalStep input).2.1 =
        (List.range input.1.length).map
          (booleanFullDiagonalUnary context) ∧
      (booleanFullDiagonalStep input).2.2 =
        (booleanAllPositions input.1).map
          (booleanFullDiagonalCell context) := by
  dsimp
  have hpivot :
      (booleanFirstPivot input.1
        (booleanDiagonalPositions input.1)).getD
          (0, 0) = position := by
    simpa [booleanFullDiagonalStep] using
      congrArg
        (fun option : Option BooleanMatrixPosition =>
          option.getD (0, 0)) hresult
  simp [booleanFullDiagonalStep, hpivot]

end SymPlGH.Complexity.Structured
