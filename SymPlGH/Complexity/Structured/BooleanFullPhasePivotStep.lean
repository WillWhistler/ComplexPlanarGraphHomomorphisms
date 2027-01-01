module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticSplit
public import SymPlGH.Complexity.Structured.BooleanFullPhasePivotCross
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivotStep

/-!
# Source-paid full-phase Boolean pivot packet

The input is an actual framed Boolean matrix and aligned four-state
unary tags. The program selects an alternating pivot from all physical
upper-triangular positions, then writes every updated unary tag,
residual-residual pair bit, and pivot-to-residual cross-bit pair.
The `Option` pivot guards the auxiliary tables on the no-pivot branch.
Their exact mod-four interpretation requires the representation
hypotheses in `BooleanFullPhasePivotInvariant`.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The input of a pivot step: a matrix and the phase tags. -/
abbrev BooleanFullPhaseStepInput :=
  BooleanMatrix × List (Fin 4)

/-- The bit encoding of `BooleanFullPhaseStepInput`. -/
abbrev booleanFullPhaseStepInputEncoding :
    BitEncoding BooleanFullPhaseStepInput :=
  prodBitEncoding booleanMatrixEncoding
    (listBitEncoding phase4BitEncoding)

/-- The output of a pivot step: an optional pivot position, the emitted tags and the remaining
    table. -/
abbrev BooleanFullPhaseStepOutput :=
  Option BooleanMatrixPosition ×
    (List (Fin 4) × (List Bool × List (Bool × Bool)))

/-- The bit encoding of `BooleanFullPhaseStepOutput`. -/
abbrev booleanFullPhaseStepOutputEncoding :
    BitEncoding BooleanFullPhaseStepOutput :=
  prodBitEncoding
    (optionBitEncoding booleanMatrixPositionEncoding)
    (prodBitEncoding
      (listBitEncoding phase4BitEncoding)
      (prodBitEncoding
        (listBitEncoding boolBitEncoding)
        (listBitEncoding
          (prodBitEncoding boolBitEncoding boolBitEncoding))))

/-- Exact semantic output, total even on malformed physical tables. -/
def booleanFullPhaseStep
    (input : BooleanFullPhaseStepInput) :
    BooleanFullPhaseStepOutput :=
  let matrix := input.1
  let phases := input.2
  let selected := booleanFirstPivot matrix
    (booleanUpperPositions matrix)
  let context : BooleanFullPhasePivotContext :=
    ((selected.getD (0, 0), matrix), phases)
  (selected,
    ((List.range matrix.length).map
        (booleanFullPivotUnary context),
      ((booleanAllPositions matrix).map
          (booleanFullPivotPair context),
        (List.range matrix.length).map
          (booleanFullPivotCross context))))

/-- One standard polynomial-time TM2 writes the complete physical
one-pivot coefficient packet. Request counts come from matrix frames. -/
noncomputable def booleanFullPhaseStepProgram :
    Program BooleanFullPhaseStepInput BooleanFullPhaseStepOutput
      booleanFullPhaseStepInputEncoding
      booleanFullPhaseStepOutputEncoding := by
  let M := booleanMatrixEncoding
  let F := listBitEncoding phase4BitEncoding
  let P := booleanMatrixPositionEncoding
  let O := optionBitEncoding P
  let U := listBitEncoding phase4BitEncoding
  let R := listBitEncoding boolBitEncoding
  let X := listBitEncoding
    (prodBitEncoding boolBitEncoding boolBitEncoding)
  let I := booleanFullPhaseStepInputEncoding
  let matrix : Program BooleanFullPhaseStepInput BooleanMatrix
      I M := projectFirst M F
  let phases : Program BooleanFullPhaseStepInput
      (List (Fin 4)) I F := projectSecond M F
  let selected := booleanCompletePivotSearchProgram.comp matrix
  let pivot := (optionGetD P (0, 0)).comp selected
  let context := (pivot.fanout matrix).fanout phases
  let indices := booleanMatrixRowIndicesProgram.comp matrix
  let positions := booleanAllPositionsProgram.comp matrix
  let unaries := booleanFullPivotUnariesProgram.comp
    (context.fanout indices)
  let pairs := booleanFullPivotPairsProgram.comp
    (context.fanout positions)
  let crosses := booleanFullPivotCrossesProgram.comp
    (context.fanout indices)
  exact (selected.fanout
    (unaries.fanout (pairs.fanout crosses))).transport
      booleanFullPhaseStep (fun input => by
        rcases input with ⟨rows, values⟩
        simp [booleanFullPhaseStep, selected, pivot,
          context, indices, positions, unaries,
          pairs, crosses, matrix, phases])

/-- The program computes one full-phase pair pivot step. -/
@[simp] theorem booleanFullPhaseStepProgram_run
    (input : BooleanFullPhaseStepInput) :
    booleanFullPhaseStepProgram.run input =
      booleanFullPhaseStep input := rfl

/-- The selected pivot is a nonzero, in-range upper-triangular
entry of the supplied physical matrix. -/
theorem booleanFullPhaseStep_selected_sound
    (input : BooleanFullPhaseStepInput)
    (pivot : BooleanMatrixPosition)
    (hselected : (booleanFullPhaseStep input).1 = some pivot) :
    pivot.1 < input.1.length ∧
      pivot.2 < input.1.length ∧
        pivot.1 < pivot.2 ∧
          booleanMatrixGet input.1 pivot = true := by
  exact booleanCompletePivotSearch_sound input.1 pivot
    (by simpa [booleanFullPhaseStep] using hselected)

/-- The three coefficient tables have physically sourced lengths. -/
theorem booleanFullPhaseStep_outputLengths
    (input : BooleanFullPhaseStepInput) :
    (booleanFullPhaseStep input).2.1.length =
        input.1.length ∧
      (booleanFullPhaseStep input).2.2.1.length =
        input.1.length * input.1.length ∧
      (booleanFullPhaseStep input).2.2.2.length =
        input.1.length := by
  simp [booleanFullPhaseStep]

/-- A successful step exposes exactly the unary, pair, and cross
coefficient computations at the selected pivot. -/
theorem booleanFullPhaseStep_selected_tables
    (input : BooleanFullPhaseStepInput)
    (pivot : BooleanMatrixPosition)
    (hselected : (booleanFullPhaseStep input).1 = some pivot) :
    let context : BooleanFullPhasePivotContext :=
      ((pivot, input.1), input.2)
    (booleanFullPhaseStep input).2.1 =
        (List.range input.1.length).map
          (booleanFullPivotUnary context) ∧
      (booleanFullPhaseStep input).2.2.1 =
        (booleanAllPositions input.1).map
          (booleanFullPivotPair context) ∧
      (booleanFullPhaseStep input).2.2.2 =
        (List.range input.1.length).map
          (booleanFullPivotCross context) := by
  dsimp
  have hpivot :
      (booleanFirstPivot input.1
        (booleanUpperPositions input.1)).getD
          (0, 0) = pivot := by
    simpa [booleanFullPhaseStep] using
      congrArg
        (fun option : Option BooleanMatrixPosition =>
          option.getD (0, 0)) hselected
  simp [booleanFullPhaseStep, hpivot]

end SymPlGH.Complexity.Structured
