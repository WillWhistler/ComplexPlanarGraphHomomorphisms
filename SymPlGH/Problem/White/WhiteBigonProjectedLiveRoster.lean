module

public import SymPlGH.Problem.Projected.ProjectedLiveHostArchive
public import SymPlGH.Problem.White.WhiteBigonWholeBankSuccessor
public import SymPlGH.Complexity.Structured.IndexRemovalTwo
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Replace the two live projected hosts at a white splice

Use the same row positions as the physical roster. The joined
host points to the fresh paid owner, while each untouched row
keeps the owner numbers of its original slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured Encoding.IndexRemoval SymPlGH.Record.BoundHostSlot

private abbrev N := natBitEncoding
private abbrev Pair := prodBitEncoding N N
private abbrev Row := listBitEncoding projectedHostLocalInstructionBits
private abbrev Rows := listBitEncoding Row
private abbrev Write := prodBitEncoding Pair Row

end SymPlGH.Record
