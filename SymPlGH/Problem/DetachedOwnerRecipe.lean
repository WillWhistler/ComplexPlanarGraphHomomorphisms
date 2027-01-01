module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeArchive
public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedVacuumRow
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Append the paid detached owner and its fresh vacuum source
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev DetachedOwnerRecipe.Store := foldedOwnerRecipeStoreBits
open DetachedOwnerRecipe
abbrev DetachedOwnerRecipe.Roots := blackLeafDetachedRecordRootBits
private abbrev Row := foldedOwnerVacuumRowBits
abbrev DetachedOwnerRecipe.Sources := foldedOwnerSourceArchiveBits
abbrev DetachedOwnerRecipe.SourceRow := listBitEncoding foldedVacuumSourceBits
abbrev DetachedOwnerRecipe.Archive := foldedOwnerRecipeArchiveBits
abbrev Entry_detachedOwnerRecipe := foldedOwnerRecipeEntryBits
abbrev Pair_detachedOwnerRecipe := prodBitEncoding Roots Store

/-- The polynomial-time program sending `(root,store)` to `appendDetachedOwnerRecipe root store`. -/
def appendDetachedOwnerRecipeProgram :
    Program (BlackLeafDetachedRecordRoot × FoldedOwnerRecipeStore) FoldedOwnerRecipeStore Pair_detachedOwnerRecipe Store := by
  let root := projectFirst Roots Store
  let store := projectSecond Roots Store
  let sources := (projectSecond Archive Sources).comp store
  let old := (projectFirst Archive Sources).comp store
  let receipt := ((projectFirst blackLeafDetachedOwnerReceiptBits (prodBitEncoding natBitEncoding
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)))).comp root)
  let source := (lengthFramedList SourceRow).comp sources
  let slot := blackLeafDetachedVacuumRowProgram.comp (receipt.fanout source)
  let insert := (sumInr foldedRegionOwnerRecipeRowBits detachedOwnerRecipeRowBits).comp (root.fanout slot)
  let region := (sumInr foldedOwnerRecipeRowBits
    (sumBitEncoding foldedRegionOwnerRecipeRowBits detachedOwnerRecipeRowBits)).comp insert
  let written := (sumInr natBitEncoding foldedOwnerRecipeBodyEntryBits).comp region
  let rows := (appendSingletonFramedList Entry_detachedOwnerRecipe).comp (old.fanout written)
  let provenance := (appendSingletonFramedList SourceRow).comp (sources.fanout (constant Pair_detachedOwnerRecipe SourceRow []))
  exact rows.fanout provenance

end SymPlGH.Record
