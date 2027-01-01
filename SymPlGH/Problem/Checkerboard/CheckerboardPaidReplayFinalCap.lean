module

public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplayClock
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayLastSize
public import SymPlGH.Problem.Checkerboard.CheckerboardPaidReplayBudget
public import SymPlGH.Problem.Initial.InitialCheckerboardTraceIndex

/-!
# Bound the terminal paid state from the entering replay
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2800

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {G Kind : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols : ℕ} (kindBits : BitEncoding Kind)

abbrev Input_checkerboardPaidReplayFinalCap := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardPaidReplayFinalCap.Ibits := fieldedNonzeroConnectedInputBits D.residuePalette
open CheckerboardPaidReplayFinalCap
private abbrev source (x : Input_checkerboardPaidReplayFinalCap D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (x : Input_checkerboardPaidReplayFinalCap D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

abbrev CheckerboardPaidReplayFinalCap.Step := fieldedCheckerboardStepBits

section Runtime

variable {Runtime : Type} (bits : BitEncoding Runtime)
  (move : Program (Option Runtime × FieldedCheckerboardStep) (Option Runtime)
    (prodBitEncoding (optionBitEncoding bits) Step) (optionBitEncoding bits))
  (seed : Program (Input_checkerboardPaidReplayFinalCap D) (Option Runtime) (Ibits D) (optionBitEncoding bits))

local notation "Output" => optionBitEncoding bits
local notation "At" => fieldedCheckerboardReplayPrefix D (Program.run move)
local notation "Replay" => fieldedCheckerboardReplayProgram (FramedProductData.residuePalette D) (Output) move (Ibits D)
  (fieldedNonzeroConnectedEdgefulProgram (FramedProductData.residuePalette D)) seed none

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram publicBoundaryDiscMap

end Runtime

local notation "State" => CheckerboardPaidWordState G k Kind a w cols
local notation "Output" => optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)

variable (cuts : Fin 5 → CheckerboardPaidWordCutProgram G k a w cols kindBits)
  (seed : Program (Input_checkerboardPaidReplayFinalCap D) (Option (CheckerboardPaidWordState G k Kind a w cols)) (Ibits D)
    (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)))

local notation "At" => checkerboardPaidWordReplayPrefix D kindBits cuts seed
local notation "Move" => checkerboardPaidWordMoveProgram kindBits cuts

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram publicBoundaryDiscMap checkerboardPaidWordMoveProgram

end SymPlGH.Record
