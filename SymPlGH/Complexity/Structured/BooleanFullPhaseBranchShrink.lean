module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseDiagonalShrink
public import SymPlGH.Complexity.Structured.BooleanFullPhasePairShrink
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed physical branch between full-phase shrink packets

The complete diagonal search is tried first. A reported diagonal
one selects the one-variable shrink; otherwise the upper-triangular
pair shrink is selected. Both candidate packets are independently
costed TM2 computations on the same physically framed table.

The first output Boolean records the chosen branch. A missing pair
pivot still leaves the pair packet's auxiliary tables uninterpreted.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A full-phase table: a Boolean matrix and a list of mod-four phase tags. -/
abbrev BooleanFullPhaseBranchInput :=
  BooleanMatrix × List (Fin 4)

/-- The bit encoding of `BooleanFullPhaseBranchInput`. -/
abbrev booleanFullPhaseBranchInputEncoding :
    BitEncoding BooleanFullPhaseBranchInput :=
  booleanFullDiagonalStepInputEncoding

/-- The output of the branch: a flag and a shrink output. -/
abbrev BooleanFullPhaseBranchOutput :=
  Bool × BooleanFullDiagonalShrinkOutput

/-- The bit encoding of `BooleanFullPhaseBranchOutput`, as pairs of `boolBitEncoding` and
    `booleanFullDiagonalShrinkOutputEncoding`. -/
abbrev booleanFullPhaseBranchOutputEncoding :
    BitEncoding BooleanFullPhaseBranchOutput :=
  prodBitEncoding boolBitEncoding
    booleanFullDiagonalShrinkOutputEncoding

/-- The diagonal-one bit at the complete search's selected position.
If the search is empty, its default diagonal cell is necessarily zero. -/
def booleanFullPhaseDiagonalFound
    (input : BooleanFullPhaseBranchInput) : Bool :=
  booleanMatrixGet input.1
    ((booleanFullDiagonalShrink input).1.getD (0, 0))

/-- Physical one-step branch and shrink, total even on malformed tables. -/
def booleanFullPhaseBranchShrink
    (input : BooleanFullPhaseBranchInput) :
    BooleanFullPhaseBranchOutput :=
  let diagonal := booleanFullPhaseDiagonalFound input
  (diagonal,
    if diagonal then booleanFullDiagonalShrink input
      else booleanFullPhasePairShrink input)

/-- Standard TM2 branch over the two pivot-shrink
programs. The branch condition itself is read from the physical
matrix at the complete diagonal search's candidate. -/
noncomputable def booleanFullPhaseBranchShrinkProgram :
    Program BooleanFullPhaseBranchInput
      BooleanFullPhaseBranchOutput
      booleanFullPhaseBranchInputEncoding
      booleanFullPhaseBranchOutputEncoding := by
  let M := booleanMatrixEncoding
  let F := listBitEncoding phase4BitEncoding
  let P := booleanMatrixPositionEncoding
  let O := optionBitEncoding P
  let T := prodBitEncoding M F
  let S := booleanFullDiagonalShrinkOutputEncoding
  let matrix : Program _ _ T M := projectFirst M F
  let diagonal := booleanFullDiagonalShrinkProgram
  let pair := booleanFullPhasePairShrinkProgram
  let selected : Program _ _ T O :=
    (projectFirst O (prodBitEncoding M F)).comp diagonal
  let position := (optionGetD P (0, 0)).comp selected
  let found : Program _ _ T boolBitEncoding :=
    booleanMatrixGetProgram.comp (position.fanout matrix)
  let chosen : Program _ _ T S :=
    (selectByBool S).comp
      (found.fanout (diagonal.fanout pair))
  exact (found.fanout chosen).transport
    booleanFullPhaseBranchShrink (fun input => by
      simp [booleanFullPhaseBranchShrink,
        booleanFullPhaseDiagonalFound,
        found, chosen, position, selected,
        diagonal, pair, matrix]
      rfl)

/-- The program computes the branch shrink: the diagonal shrink when a diagonal pivot exists, and
    the pair shrink otherwise. -/
@[simp] theorem booleanFullPhaseBranchShrinkProgram_run
    (input : BooleanFullPhaseBranchInput) :
    booleanFullPhaseBranchShrinkProgram.run input =
      booleanFullPhaseBranchShrink input := rfl

end SymPlGH.Complexity.Structured
