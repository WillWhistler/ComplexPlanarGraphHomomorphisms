module

public import SymPlGH.Problem.Checkerboard.CheckerboardRootCalibrationTable
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplayClock
public import SymPlGH.Problem.Live.LiveFoldedReplayLoad

/-!
# Charge the live placement and its retained recipes at each paid cut
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

variable {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols : ℕ}
  (kindBits : BitEncoding Kind)

local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "Output" => optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)

private abbrev Names := listBitEncoding natBitEncoding
private abbrev Bindings := originalDecoderOccurrencesBits

open SymPlGH.UnitEquation

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_checkerboardPaidReplayBudget := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardPaidReplayBudget.Ibits := fieldedNonzeroConnectedInputBits D.residuePalette
open CheckerboardPaidReplayBudget
private abbrev trace (x : Input_checkerboardPaidReplayBudget D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev source (x : Input_checkerboardPaidReplayBudget D) := publicBlockFaceMap x.val.val.val.val.graph

variable (cuts : Fin 5 → CheckerboardPaidWordCutProgram G k a w cols kindBits)
  (seed : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (Option (CheckerboardPaidWordState G k Kind a w cols)) (Ibits D)
    (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)))

local notation "PrefixAt" => checkerboardPaidWordReplayPrefix D kindBits cuts seed

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram publicBoundaryDiscMap

section Runtime

variable {Runtime : Type} (runtimeBits : BitEncoding Runtime)
  (move : Program (Option Runtime × FieldedCheckerboardStep) (Option Runtime)
    (prodBitEncoding (optionBitEncoding runtimeBits) fieldedCheckerboardStepBits) (optionBitEncoding runtimeBits))
  (seed : Program (Input_checkerboardPaidReplayBudget D) (Option Runtime) (Ibits D) (optionBitEncoding runtimeBits))

local notation "RuntimeBits" => optionBitEncoding runtimeBits

end Runtime

end SymPlGH.Record
