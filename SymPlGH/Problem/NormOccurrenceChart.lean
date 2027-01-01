module

public import SymPlGH.Problem.NormCompactBindings
public import SymPlGH.Problem.Record.RecordOccurrenceLabels
public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixProgram

/-!
# The norm witness chart uses the entry tape's catalogue

One prefix coordinate represents each shared name. The suffix
reads the original two occurrence rows in their own order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted

private abbrev namesBits := listBitEncoding natBitEncoding
private abbrev markerBits := listBitEncoding unitBitEncoding

end SymPlGH.Record
