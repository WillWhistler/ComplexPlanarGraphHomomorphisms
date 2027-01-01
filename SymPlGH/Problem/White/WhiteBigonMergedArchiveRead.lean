module

public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree
public import SymPlGH.Problem.White.WhiteBigonArchivedHostValue
public import SymPlGH.Problem.White.WhiteBigonAllocatedHostRows
public import SymPlGH.Problem.Live.LiveHostSlotDirectoryAppendPassages

/-!
# Open the actual merged white-bigon host

The last successor row keeps its original right corner. Its
middle is the original interval when no strand crosses, or the
last saved layer when the chronological cut issues a passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

variable {Strip : Type} (stripBits : BitEncoding Strip) (word address : Program Strip ℕ stripBits natBitEncoding)

attribute [local irreducible] whiteBigonBoundHostStateProgram whiteBigonPlacedArchiveOwners

end SymPlGH.Record
