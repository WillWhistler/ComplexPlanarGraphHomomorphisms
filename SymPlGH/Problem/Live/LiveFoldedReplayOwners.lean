module

public import SymPlGH.Problem.Live.LiveFoldedOwners
public import SymPlGH.Problem.PersistentFoldedSubdivisionCoefficients

/-!
# Live owner sites and persistent cup word keys
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The live coefficient index and the fixed original atlas limit
with the chronological cup words beyond it. -/
abbrev LiveFoldedCoefficientIndex := List (Option ℕ) × (ℕ × List (Option FoldedSubdivisionCupWords))

/-- The live owners and their coefficients. -/
abbrev LiveFoldedReplayOwners := LiveFoldedOwners × LiveFoldedCoefficientIndex

abbrev LiveLiveFoldedReplayOwners.Store := foldedOwnerRecipeStoreBits
open LiveLiveFoldedReplayOwners
abbrev Marks_liveFoldedReplayOwners := listBitEncoding foldedOwnerVacuumRowBits
abbrev LiveLiveFoldedReplayOwners.Index := listBitEncoding (optionBitEncoding natBitEncoding)
abbrev LiveLiveFoldedReplayOwners.Words := listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits)
abbrev LiveLiveFoldedReplayOwners.Catalogue := prodBitEncoding natBitEncoding Words
abbrev LiveLiveFoldedReplayOwners.Bounds := prodBitEncoding Index Catalogue

/-- The bit encoding of `LiveFoldedCoefficientIndex`. -/
abbrev liveFoldedCoefficientIndexBits : BitEncoding LiveFoldedCoefficientIndex := Bounds

/-- The bit encoding of `LiveFoldedReplayOwners`, as pairs of `liveFoldedOwnersBits` and `Bounds`. -/
abbrev liveFoldedReplayOwnersBits : BitEncoding LiveFoldedReplayOwners :=
  prodBitEncoding liveFoldedOwnersBits (Bounds)

/-- The persistent writer shares the recipe archive with the
live owner directory. It also sees the original catalogue limit. -/
def liveFoldedReplayOwnersCoefficients (owners : LiveFoldedReplayOwners) : FoldedSubdivisionCoefficientIndex :=
  ((owners.1.1,owners.2.1),owners.2.2)

/-- Read the exact coefficient and cup addresses of the entering state. -/
def liveFoldedReplayOwnersCoefficientsProgram :
    Program LiveFoldedReplayOwners FoldedSubdivisionCoefficientIndex
      liveFoldedReplayOwnersBits foldedSubdivisionCoefficientIndexBits := by
  let owners := projectFirst liveFoldedOwnersBits Bounds
  let book := (projectFirst Store Marks_liveFoldedReplayOwners).comp owners
  let extra := projectSecond liveFoldedOwnersBits Bounds
  let index := (projectFirst Index Catalogue).comp extra
  let cups := (projectSecond Index Catalogue).comp extra
  exact (book.fanout index).fanout cups

end SymPlGH.Record
