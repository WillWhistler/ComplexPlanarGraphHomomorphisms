module

public import SymPlGH.Problem.ArchivedHostLeafPaths

/-!
# Read the continuous signed word of a saved host

A decoder contributes its original word. A unary node contributes
the dual of the old strip, the child's word, and the same strip
again. A product concatenates the two words in order. The program
writes addresses of words and does not expand their letters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- One original decoder or strip, and its dual bit. -/
abbrev SavedHostWordPiece := (ArchivedHostFringe ⊕ ℕ) × Bool

namespace SavedHostTree

end SavedHostTree

private abbrev N := natBitEncoding
private abbrev U := unitBitEncoding
private abbrev B := boolBitEncoding
private abbrev F := archivedHostFringeBits
private abbrev Choices := listBitEncoding U
private abbrev Leaf := optionBitEncoding F
private abbrev LeafToken := prodBitEncoding Leaf Choices
private abbrev Strip := prodBitEncoding N Choices
private abbrev Product := prodBitEncoding U Choices
private abbrev Token := layeredHostInstructionBits F
private abbrev Tokens := listBitEncoding Token
private abbrev Piece := prodBitEncoding (sumBitEncoding F N) B
private abbrev Word := listBitEncoding Piece
private abbrev Stack := listBitEncoding Word
private abbrev Update := prodBitEncoding Stack Token

private def readLeaf :=
  twoWaySumProgram (projectFirst Leaf Choices) (constant (sumBitEncoding Strip Product) Leaf none)

private def readStrip :=
  twoWaySumProgram (constant LeafToken N 0) (twoWaySumProgram
    (projectFirst N Choices) (constant Product N 0))

private def isLeaf := twoWaySumProgram (constant LeafToken B true) (constant (sumBitEncoding Strip Product) B false)

private def isStrip := twoWaySumProgram (constant LeafToken B false)
  (twoWaySumProgram (constant Strip B true) (constant Product B false))

end SymPlGH.Record
