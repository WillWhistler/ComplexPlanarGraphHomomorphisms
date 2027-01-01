module

public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplay
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayPrefixMeasure

/-!
# The chronological invariant of the common paid replay
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2600

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols l r : ℕ}
  {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R) (kindBits : BitEncoding Kind)

abbrev Input_checkerboardPaidWordReplayClock := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardPaidWordReplayClock.Ibits := fieldedNonzeroConnectedInputBits D.residuePalette
open CheckerboardPaidWordReplayClock
abbrev CheckerboardPaidWordReplayClock.trace (x : Input_checkerboardPaidWordReplayClock D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev source (x : Input_checkerboardPaidWordReplayClock D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev Step := fieldedCheckerboardStepBits

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- The exact state of the replay after the requested prefix of its printed trace. -/
abbrev fieldedCheckerboardReplayPrefix {Runtime : Type} (move : Runtime × FieldedCheckerboardStep → Runtime)
    (seed : Runtime) (x : Input_checkerboardPaidWordReplayClock D) (clock : ℕ) : Runtime :=
  stateAfter move seed ((trace D x).take clock)

local notation "Paired" => CheckerboardPaidWordState G k Kind a w cols
local notation "Output" => optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)

variable (cuts : Fin 5 → CheckerboardPaidWordCutProgram G k a w cols kindBits)
  (seed : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (Option (CheckerboardPaidWordState G k Kind a w cols)) (Ibits D)
    (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)))

local notation "Move" => checkerboardPaidWordMoveProgram kindBits cuts

/-- The paid replay state after `clock` moves. -/
abbrev checkerboardPaidWordReplayPrefix (x : Input_checkerboardPaidWordReplayClock D) (clock : ℕ) : Option Paired :=
  fieldedCheckerboardReplayPrefix D (Move).run (seed.run x) x clock

local notation "ReplayAt" => checkerboardPaidWordReplayPrefix D kindBits cuts seed

/-- At clock zero the paid replay prefix is the seed state. -/
@[simp] theorem checkerboardPaidWordReplayPrefix_zero (x : Input_checkerboardPaidWordReplayClock D) :
    (ReplayAt) x 0 = seed.run x := by
  unfold checkerboardPaidWordReplayPrefix fieldedCheckerboardReplayPrefix
  rw [List.take_zero,stateAfter_nil]

attribute [local irreducible] checkerboardPaidWordMoveProgram

end SymPlGH.Record
