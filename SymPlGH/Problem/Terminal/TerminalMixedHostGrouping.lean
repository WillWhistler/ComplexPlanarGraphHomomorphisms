module

public import SymPlGH.Problem.Terminal.TerminalMixedHostPostorder
public import SymPlGH.Problem.BlackBigon.BlackBigonArchivedGroupWords

/-!
# Group the final physical host and its original COPY roots

The paid interchange reads all leaves of the selected host,
including the decoder leaves at each original terminal corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeFringeEntry

private abbrev N := natBitEncoding
private abbrev Names := listBitEncoding N
private abbrev WordState := prodBitEncoding groupedWordStateBits (prodBitEncoding Names Names)
private abbrev Tape := listBitEncoding archivedHostTokenBits
private abbrev Rows := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
private abbrev Live := prodBitEncoding (prodBitEncoding Rows liveHostSlotDirectoryBits) selectedHostRecipeInputBits
private abbrev Input := prodBitEncoding WordState Live

end SymPlGH.Record
