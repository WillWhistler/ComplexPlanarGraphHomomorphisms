module

public import SymPlGH.Problem.NormAddressedWords
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# Compact names for the two norm copies

The occurrence lists pay for all logical variables. A first-occurrence
catalogue gives a dense position to each name after sewing the seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted

private abbrev N := natBitEncoding
private abbrev Row := listBitEncoding N
private abbrev Pair := prodBitEncoding Row Row

end SymPlGH.Record
