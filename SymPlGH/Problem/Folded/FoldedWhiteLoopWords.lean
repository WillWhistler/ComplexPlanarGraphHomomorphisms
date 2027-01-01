module

public import SymPlGH.Problem.White.WhiteBigonClearedBankWords

/-!
# Keep the stem, saved host and whole folded loop on one word tape

The loop is the stem word followed by the old host word. The
archive still addresses the host word alone at its saved passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_foldedWhiteLoopWords := natBitEncoding
private abbrev Addresses := listBitEncoding N_foldedWhiteLoopWords
abbrev Pair_foldedWhiteLoopWords := prodBitEncoding N_foldedWhiteLoopWords N_foldedWhiteLoopWords
private abbrev Input := prodBitEncoding groupedWordStateBits (prodBitEncoding Addresses Addresses)
private abbrev Banks := prodBitEncoding addressedWordBits Pair_foldedWhiteLoopWords

/-- The words of a folded white loop. -/
abbrev FoldedWhiteLoopWords := AddressedWord × (ℕ × (ℕ × ℕ))
/-- The bit encoding of `FoldedWhiteLoopWords`. -/
abbrev foldedWhiteLoopWordsBits : BitEncoding FoldedWhiteLoopWords :=
  prodBitEncoding addressedWordBits (prodBitEncoding N_foldedWhiteLoopWords Pair_foldedWhiteLoopWords)

end SymPlGH.Record
