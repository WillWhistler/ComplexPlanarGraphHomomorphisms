module

public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedReceipt
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayBlackMoves

/-!
# Retain the detached completion at the printed black-leaf cut
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

attribute [local irreducible] blackLeafFrozenStackRuntimeProgram blackLeafFrozenGraftProgram
  blackLeafMeasuredBaseFanProgram blackLeafMeasuredBaseFanLedgerProgram
  checkerboardReplayMoveProgram blackLeafDetachedChoiceProgram blackLeafFrozenStackArgumentProgram
  blackLeafStackRuntimeProgram blackBigonProjectedMarksProgram blackLeafResolvedFreezeProgram

variable {Context G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  (context : BitEncoding Context)

local notation "E" => ScalarLedger G k
local notation "State" => CheckerboardReplayState G k

end SymPlGH.Record
