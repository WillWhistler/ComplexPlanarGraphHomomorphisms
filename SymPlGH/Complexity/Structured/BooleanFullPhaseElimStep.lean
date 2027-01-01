module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseBranchShrink
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.GaussianPairBlockProduct

/-!
# One costed full-phase elimination transition

The state contains the current physical square table and separate
lists of extracted unary and hyperbolic phase tags. One transition
tries the complete diagonal search, then the complete upper-pair
search. On a selected pivot it appends exactly one supplied block tag
and replaces the table by the checked shrink packet. With no pivot it
leaves the state unchanged, so later fuel markers are harmless.

This module costs one transition. Iteration and its uniform state-size
bound are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The elimination state: the remaining table and the emitted unary and pair tags. -/
abbrev BooleanFullPhaseElimState :=
  BooleanFullPhaseBranchInput ×
    (List (Fin 4) × List (Fin 4 × Fin 4))

/-- The bit encoding of `BooleanFullPhaseElimState`, as pairs of
    `booleanFullPhaseBranchInputEncoding` and `gaussianBlockInputEncoding`. -/
abbrev booleanFullPhaseElimStateEncoding :
    BitEncoding BooleanFullPhaseElimState :=
  prodBitEncoding booleanFullPhaseBranchInputEncoding
    gaussianBlockInputEncoding

/-- The selected pivot bit, read from the original physical matrix.
If both complete searches fail, their default cell is false. -/
def booleanFullPhaseBranchPivotBit
    (table : BooleanFullPhaseBranchInput) : Bool :=
  booleanMatrixGet table.1
    ((booleanFullPhaseBranchShrink table).2.1.getD (0, 0))

/-- Total one-step transition on arbitrary framed input words. -/
def booleanFullPhaseElimStep
    (state : BooleanFullPhaseElimState) :
    BooleanFullPhaseElimState :=
  let table := state.1
  let accum := state.2
  let branch := booleanFullPhaseBranchShrink table
  let pivot := branch.2.1.getD (0, 0)
  let first := table.2[pivot.1]?.getD 0
  let second := table.2[pivot.2]?.getD 0
  if booleanFullPhaseBranchPivotBit table then
    (branch.2.2,
      if branch.1 then
        (accum.1 ++ [first], accum.2)
      else
        (accum.1, accum.2 ++ [(first, second)]))
  else state

/-- Standard TM2 for one branch, selected-tag extraction, and
physical state update. Every lookup and append receives a framed
source word. -/
noncomputable def booleanFullPhaseElimStepProgram :
    Program BooleanFullPhaseElimState BooleanFullPhaseElimState
      booleanFullPhaseElimStateEncoding
      booleanFullPhaseElimStateEncoding := by
  let M := booleanMatrixEncoding
  let F := listBitEncoding phase4BitEncoding
  let P := booleanMatrixPositionEncoding
  let O := optionBitEncoding P
  let T := booleanFullPhaseBranchInputEncoding
  let A := gaussianBlockInputEncoding
  let S := booleanFullPhaseElimStateEncoding
  let R := booleanFullDiagonalShrinkOutputEncoding
  let Q := prodBitEncoding phase4BitEncoding phase4BitEncoding
  let G := listBitEncoding Q
  let U := listBitEncoding phase4BitEncoding
  let branchEncoding := booleanFullPhaseBranchOutputEncoding
  let table : Program _ _ S T := projectFirst T A
  let accum : Program _ _ S A := projectSecond T A
  let matrix : Program _ _ S M :=
    (projectFirst M F).comp table
  let phases : Program _ _ S F :=
    (projectSecond M F).comp table
  let oldUnary : Program _ _ S U :=
    (projectFirst U G).comp accum
  let oldPairs : Program _ _ S G :=
    (projectSecond U G).comp accum
  let branch : Program _ _ S branchEncoding :=
    booleanFullPhaseBranchShrinkProgram.comp table
  let isDiagonal : Program _ _ S boolBitEncoding :=
    (projectFirst boolBitEncoding R).comp branch
  let shrunk : Program _ _ S R :=
    (projectSecond boolBitEncoding R).comp branch
  let selected : Program _ _ S O :=
    (projectFirst O T).comp shrunk
  let nextTable : Program _ _ S T :=
    (projectSecond O T).comp shrunk
  let position : Program _ _ S P :=
    (optionGetD P (0, 0)).comp selected
  let firstIndex : Program _ _ S natBitEncoding :=
    (projectFirst natBitEncoding natBitEncoding).comp position
  let secondIndex : Program _ _ S natBitEncoding :=
    (projectSecond natBitEncoding natBitEncoding).comp position
  let firstTag : Program _ _ S phase4BitEncoding :=
    (selectFramedListGetD phase4BitEncoding 0).comp
      (firstIndex.fanout phases)
  let secondTag : Program _ _ S phase4BitEncoding :=
    (selectFramedListGetD phase4BitEncoding 0).comp
      (secondIndex.fanout phases)
  let found : Program _ _ S boolBitEncoding :=
    booleanMatrixGetProgram.comp (position.fanout matrix)
  let newUnary : Program _ _ S U :=
    (appendSingletonFramedList phase4BitEncoding).comp
      (oldUnary.fanout firstTag)
  let newPairs : Program _ _ S G :=
    (appendSingletonFramedList Q).comp
      (oldPairs.fanout (firstTag.fanout secondTag))
  let diagonalAccum : Program _ _ S A :=
    newUnary.fanout oldPairs
  let pairAccum : Program _ _ S A :=
    oldUnary.fanout newPairs
  let chosenAccum : Program _ _ S A :=
    (selectByBool A).comp
      (isDiagonal.fanout
        (diagonalAccum.fanout pairAccum))
  let candidate : Program _ _ S S :=
    nextTable.fanout chosenAccum
  exact ((selectByBool S).comp
    (found.fanout
      (candidate.fanout (Program.identity S)))).transport
      booleanFullPhaseElimStep (fun state => by
        rcases state with ⟨tableValue, accumValue⟩
        rfl)

/-- The program computes one elimination step. -/
@[simp] theorem booleanFullPhaseElimStepProgram_run
    (state : BooleanFullPhaseElimState) :
    booleanFullPhaseElimStepProgram.run state =
      booleanFullPhaseElimStep state := rfl

end SymPlGH.Complexity.Structured
