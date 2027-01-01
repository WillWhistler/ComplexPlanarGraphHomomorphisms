module

public import SymPlGH.Problem.Swept.SweptRegionRetainedSourceReads
public import SymPlGH.Problem.RegionOwnerEntryBits

/-!
# Count a fused swept region and its two source rows
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2500

namespace SymPlGH.Record

open SymPlGH

abbrev SweptRegionOwnerCharge.Store := foldedOwnerRecipeStoreBits
open SweptRegionOwnerCharge
abbrev SweptRegionOwnerCharge.Entry := foldedOwnerRecipeEntryBits
private abbrev Slot := foldedOwnerVacuumRowBits
abbrev SweptRegionOwnerCharge.Roster := listBitEncoding foldedVacuumSourceBits
private abbrev Catalogue := foldedOwnerCupCatalogueBits

/-- The retained sources of a swept region have bounded encoded size. -/
theorem sweptRegionRetainedSources_charge (labels : Option ℕ × Option ℕ) (original : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) :
    let right := original.filter (fun row => row.2.2.1 != false)
    let left := original.filter (fun row => row.2.2.1 != true)
    foldedOwnerSourceArchiveBits.size (sweptRegionRetainedSources labels original archive).2 ≤
      foldedOwnerSourceArchiveBits.size archive+2*(Roster.size right+1)+2*(Roster.size left+1) := by
  intro right left
  let first := foldedRetainedSourceProgram.run ((labels.1,right),archive)
  let next := foldedRetainedSourceProgram.run ((labels.2,left),first.2)
  have payRight := foldedRetainedSourceProgram_charge labels.1 right archive
  have payLeft := foldedRetainedSourceProgram_charge labels.2 left first.2
  change foldedOwnerSourceArchiveBits.size first.2 ≤ foldedOwnerSourceArchiveBits.size archive+2*(Roster.size right+1)
    at payRight
  change foldedOwnerSourceArchiveBits.size next.2 ≤ foldedOwnerSourceArchiveBits.size first.2+2*(Roster.size left+1)
    at payLeft
  change foldedOwnerSourceArchiveBits.size next.2 ≤ _
  omega

/-- Appending a swept region recipe increases the store size by at most four times the entry size
    plus twice each retained roster size, with constants. -/
theorem appendSweptRegionOwnerRecipe_charge (store : FoldedOwnerRecipeStore) (input : SweptRegionOwnerRecipeInput) :
    let original := input.2.1.1
    let labels := input.2.2
    let sources := sweptRegionRetainedSources labels original store.2
    let row : FoldedOwnerRecipeEntry := .region (none,input.1,sources.1,input.2.1)
    let right := original.filter (fun s => s.2.2.1 != false)
    let left := original.filter (fun s => s.2.2.1 != true)
    Store.size (appendSweptRegionOwnerRecipe store input) ≤
      Store.size store+4*(Entry.size row+1)+2*(Roster.size right+1)+2*(Roster.size left+1) := by
  intro original labels sources row right left
  change Store.size (store.1 ++ [row],sources.2) ≤ _
  rw [prodBitEncoding_size foldedOwnerRecipeArchiveBits foldedOwnerSourceArchiveBits,
      prodBitEncoding_size foldedOwnerRecipeArchiveBits foldedOwnerSourceArchiveBits store]
  change 2*(listBitEncoding Entry).size (store.1 ++ [row])+1+foldedOwnerSourceArchiveBits.size sources.2 ≤
    2*(listBitEncoding Entry).size store.1+1+foldedOwnerSourceArchiveBits.size store.2+
      4*(Entry.size row+1)+2*(Roster.size right+1)+2*(Roster.size left+1)
  rw [listBitEncoding_append_singleton_charge Entry]
  have sourcePaid : foldedOwnerSourceArchiveBits.size sources.2 ≤
      foldedOwnerSourceArchiveBits.size store.2+2*(Roster.size right+1)+2*(Roster.size left+1) :=
    sweptRegionRetainedSources_charge labels original store.2
  omega

end SymPlGH.Record
