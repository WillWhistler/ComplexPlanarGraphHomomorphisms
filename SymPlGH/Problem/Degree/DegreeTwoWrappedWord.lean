module

public import SymPlGH.Problem.Degree.DegreeTwoWrappedReplay
public import SymPlGH.Problem.SavedHostAddressedPacket

/-!
# The addressed word printed by the wrapped degree-two move

The owner catalogue, the enlarged strip registry and the root replay
use the same selected archive row. Its word is compiled by adding three
instructions per strip and one instruction per product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted

attribute [local irreducible] degreeTwoWrappedReplayProgram degreeTwoWrappedArcsProgram
  degreeTwoCyclicSavedAndBoundProgram degreeTwoSavedWordReplayProgram savedHostArchiveWordProgram

end SymPlGH.Record
