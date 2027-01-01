module

public import SymPlGH.Complexity.Structured.BooleanAlternatingCandidateList
public import SymPlGH.Complexity.Structured.BooleanQuadraticPivot
public import SymPlGH.Complexity.Structured.Option

/-!
# One complete, costed Boolean alternating pivot step

The physical input consists of a framed Boolean matrix and an aligned
framed list of quadratic basis bits. The number of basis vectors is the
actual number of matrix rows. A standard TM2 generates all upper-triangle
candidate positions, searches for the first nonzero pivot, generates all
row-major matrix positions, and runs the checked matrix and phase
updates at that pivot. The result retains an `Option` pivot. When no
pivot exists, the total machine uses `(0,0)` for its auxiliary output
tables; consumers must inspect the option before using those tables.

This is exactly one pivot and does not assert that recursive elimination
is polynomial-time or that malformed/nonalternating matrices represent
the intended form.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Physical matrix and aligned quadratic basis values. -/
abbrev BooleanPivotStepInput := BooleanMatrix × List Bool

/-- The bit encoding of `BooleanPivotStepInput`. -/
abbrev booleanPivotStepInputEncoding :
    BitEncoding BooleanPivotStepInput :=
  prodBitEncoding booleanMatrixEncoding
    (listBitEncoding boolBitEncoding)

/-- Chosen pivot, all transformed matrix cells in row-major order,
and one basis/phase record for each input row. -/
abbrev BooleanPivotStepOutput :=
  Option BooleanMatrixPosition ×
    (List Bool × List BooleanPivotBasisPhase)

/-- The bit encoding of `BooleanPivotStepOutput`. -/
abbrev booleanPivotStepOutputEncoding :
    BitEncoding BooleanPivotStepOutput :=
  prodBitEncoding
    (optionBitEncoding booleanMatrixPositionEncoding)
    (prodBitEncoding
      (listBitEncoding boolBitEncoding)
      (listBitEncoding booleanPivotBasisPhaseEncoding))

/-- Every row-major position in the physical matrix's row count. -/
def booleanAllPositions (matrix : BooleanMatrix) :
    List BooleanMatrixPosition :=
  (List.range matrix.length).flatMap fun i =>
    (List.range matrix.length).map fun j => (i, j)

/-- Standard TM2 constructor for every row-major position. -/
noncomputable def booleanAllPositionsProgram :
    Program BooleanMatrix (List BooleanMatrixPosition)
      booleanMatrixEncoding
      (listBitEncoding booleanMatrixPositionEncoding) :=
  ((cartesianFramedList natBitEncoding natBitEncoding).comp
    (booleanMatrixRowIndicesProgram.fanout
      booleanMatrixRowIndicesProgram)).transport
        booleanAllPositions (fun matrix => by
          simp [booleanAllPositions, List.flatMap_def])

/-- The program lists all positions of the square matrix in row-major order. -/
@[simp] theorem booleanAllPositionsProgram_run
    (matrix : BooleanMatrix) :
    booleanAllPositionsProgram.run matrix =
      booleanAllPositions matrix := rfl

/-- An `n`-row square matrix has `n * n` positions. -/
@[simp] theorem booleanAllPositions_length
    (matrix : BooleanMatrix) :
    (booleanAllPositions matrix).length =
      matrix.length * matrix.length := by
  rw [booleanAllPositions, List.length_flatMap]
  simp

/-- Semantic total one-step output. The option guards the auxiliary
tables in the no-pivot case. -/
def booleanPivotStep
    (input : BooleanPivotStepInput) :
    BooleanPivotStepOutput :=
  let matrix := input.1
  let phase := input.2
  let selected := booleanFirstPivot matrix
    (booleanUpperPositions matrix)
  let pivot := selected.getD (0, 0)
  let context := (pivot, matrix)
  (selected,
    ((booleanAllPositions matrix).map
      (booleanPivotCell context),
     (List.range matrix.length).map
       (booleanPivotBasisPhase (context, phase))))

/-- Standard polynomial-time TM2 for one full pivot step. Every
matrix-cell and basis-index request is generated from actual row frames. -/
noncomputable def booleanPivotStepProgram :
    Program BooleanPivotStepInput BooleanPivotStepOutput
      booleanPivotStepInputEncoding
      booleanPivotStepOutputEncoding := by
  let M := booleanMatrixEncoding
  let Q := listBitEncoding boolBitEncoding
  let P := booleanMatrixPositionEncoding
  let I := booleanPivotStepInputEncoding
  let matrix : Program BooleanPivotStepInput BooleanMatrix
      I M := projectFirst M Q
  let phase : Program BooleanPivotStepInput (List Bool)
      I Q := projectSecond M Q
  let selected := booleanCompletePivotSearchProgram.comp matrix
  let pivot := (optionGetD P (0, 0)).comp selected
  let indices := booleanMatrixRowIndicesProgram.comp matrix
  let allPositions := booleanAllPositionsProgram.comp matrix
  let context := pivot.fanout matrix
  let quadraticContext := context.fanout phase
  let cells := booleanPivotRowsProgram.comp
    (context.fanout allPositions)
  let basisPhases := booleanPivotBasisPhasesProgram.comp
    (quadraticContext.fanout indices)
  exact (selected.fanout (cells.fanout basisPhases)).transport
    booleanPivotStep (fun input => by
      rcases input with ⟨rows, values⟩
      simp [booleanPivotStep, selected, pivot,
        indices, allPositions, context,
        quadraticContext, cells, basisPhases,
        matrix, phase])

/-- The program computes one Boolean pivot step. -/
@[simp] theorem booleanPivotStepProgram_run
    (input : BooleanPivotStepInput) :
    booleanPivotStepProgram.run input =
      booleanPivotStep input := rfl

end SymPlGH.Complexity.Structured
