module

public import SymPlGH.Bridge.Gaussian.GaussianBorderedAuxiliaryPrefixProgram
public import SymPlGH.Bridge.Gaussian.GaussianCanonicalWireRecordProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.TM2.NatShift

/-!
# Costed global indices for one bordered auxiliary block

The physical part of the augmented matrix has two numeric modes for
each physical wire-mode pair. A bordered vertex's auxiliary block
starts after that part and after the ranks of all earlier vertices.
Given those two binary counts and one actual frame per local
auxiliary mode, the program prints the exact global numeric indices.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev auxIndexInputEncoding :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding
      (listBitEncoding unitBitEncoding))

/-- A standard TM2 places the framed local auxiliary indices after
the complete physical prefix and the preceding vertex auxiliaries. -/
noncomputable def numericBorderedAuxiliaryGlobalIndicesProgram :
    Program (ℕ × (ℕ × List Unit)) (List ℕ)
      auxIndexInputEncoding (listBitEncoding natBitEncoding) := by
  let physicalPairs := projectFirst natBitEncoding
    (prodBitEncoding natBitEncoding
      (listBitEncoding unitBitEncoding))
  let suffix := projectSecond natBitEncoding
    (prodBitEncoding natBitEncoding
      (listBitEncoding unitBitEncoding))
  let earlier := (projectFirst natBitEncoding
    (listBitEncoding unitBitEncoding)).comp suffix
  let tokens := (projectSecond natBitEncoding
    (listBitEncoding unitBitEncoding)).comp suffix
  let base := add.comp
    ((SymPlGH.Complexity.TM2NatShift.doubleProgram.comp
      physicalPairs).fanout earlier)
  let locals := wirePairIndicesProgram.comp tokens
  exact (retainedWordRow add).comp (base.fanout locals)

/-- The auxiliary index program lists the global indices of the auxiliary modes. -/
theorem numericBorderedAuxiliaryGlobalIndicesProgram_run
    (physicalPairs earlier : ℕ) (tokens : List Unit) :
    numericBorderedAuxiliaryGlobalIndicesProgram.run
        (physicalPairs, (earlier, tokens)) =
      (List.range tokens.length).map fun mode =>
        2 * physicalPairs + earlier + mode := by
  simp [numericBorderedAuxiliaryGlobalIndicesProgram,
    add_run, SymPlGH.Complexity.TM2NatShift.doubleProgram]

end SymPlGH.Bridge.Gaussian
