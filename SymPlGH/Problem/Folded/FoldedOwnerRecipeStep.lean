module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeArchive
public import SymPlGH.Problem.Folded.FoldedIndexedCoefficientOwners

/-!
# Append the new folded coefficient at the actual numbered receipt

The recipe takes the ordered old coefficient handles from the measured
root and grafts. It checks the assigned bank against the receipt
and allocates the surviving source from the same old roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

abbrev N_foldedOwnerRecipeStep := natBitEncoding
abbrev B_foldedOwnerRecipeStep := boolBitEncoding
abbrev FoldedOwnerRecipeStep.O := optionBitEncoding N_foldedOwnerRecipeStep
open FoldedOwnerRecipeStep
abbrev L_foldedOwnerRecipeStep := listBitEncoding N_foldedOwnerRecipeStep
abbrev FoldedOwnerRecipeStep.S := foldedVacuumSourceBits
abbrev FoldedOwnerRecipeStep.SS := listBitEncoding S
abbrev R_foldedOwnerRecipeStep := checkerboardReplayOpenFoldReceiptBits
abbrev End_foldedOwnerRecipeStep := prodBitEncoding B_foldedOwnerRecipeStep O
abbrev Body_foldedOwnerRecipeStep := foldedOwnerRecipeBodyBits
abbrev Ref_foldedOwnerRecipeStep := listBitEncoding O
abbrev Rows_foldedOwnerRecipeStep := prodBitEncoding SS SS
abbrev FoldedOwnerRecipeStep.Tail := prodBitEncoding Ref_foldedOwnerRecipeStep Rows_foldedOwnerRecipeStep
abbrev Input_foldedOwnerRecipeStep := foldedOwnerRecipeInputBits
abbrev FoldedOwnerRecipeStep.Store := foldedOwnerRecipeStoreBits
abbrev FoldedOwnerRecipeStep.Saved := prodBitEncoding Store Input_foldedOwnerRecipeStep
abbrev FoldedOwnerRecipeStep.Request := prodBitEncoding R_foldedOwnerRecipeStep Saved
abbrev Output_foldedOwnerRecipeStep := optionBitEncoding Store
abbrev FoldedOwnerRecipeStep.Coordinate := prodBitEncoding O O

/-- The polynomial-time program sending `(first,second)` to `decide (first = second)`. -/
def sameOptionalNumberProgram :
    Program (Option ℕ × Option ℕ) Bool Coordinate B_foldedOwnerRecipeStep := by
  let first := projectFirst O O
  let second := projectSecond O O
  let phase := (optionIsSome N_foldedOwnerRecipeStep).parallel (optionIsSome N_foldedOwnerRecipeStep)
  let keys := (optionGetD N_foldedOwnerRecipeStep 0).comp first |>.fanout ((optionGetD N_foldedOwnerRecipeStep 0).comp second)
  let samePhase := (ofFiniteDomain (prodBitEncoding B_foldedOwnerRecipeStep B_foldedOwnerRecipeStep) B_foldedOwnerRecipeStep (fun p => p.1 == p.2)).comp phase
  exact andBoolProgram.comp (samePhase.fanout (equal.comp keys))

/-- The unchanged old prefix precedes the appended folded body.
Only the exposed source at the other shore survives the fold. -/
def appendFoldedOwnerRecipe (receipt : CheckerboardReplayOpenFoldReceipt) (store : FoldedOwnerRecipeStore)
    (body : RationalBodyGraftInput × List BodyEdit) (handles : List ℕ) (original transported : List FoldedVacuumSource)
    (labels : Option ℕ × Option ℕ) : FoldedOwnerRecipeStore :=
  let shore := receipt.2.1
  let provenance := original.filter (fun row => row.2.2.1 != shore)
  let selected := if shore then labels.2 else labels.1
  let source := foldedRetainedSourceProgram.run ((selected,provenance),store.2)
  let slot := if shore then (none,source.1) else (source.1,none)
  (store.1 ++ [.folded (receipt,body,handles,slot,provenance,transported)],source.2)

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

attribute [local irreducible] foldedRetainedSourceProgram foldedOppositeSourcesProgram
    foldedIndexedCoefficientOwnersProgram
  CurrentBanks.gatherSlotsProgram

set_option maxRecDepth 2150 in
/-- Build and check the attached record at the literal receipt.
The structured machine copies references to previous coefficients. -/
def foldedOwnerRecipeStepProgram :
    Program (CheckerboardReplayOpenFoldReceipt × (FoldedOwnerRecipeStore × FoldedOwnerRecipeInput))
      (Option FoldedOwnerRecipeStore) Request Output_foldedOwnerRecipeStep := by
  let receipt := projectFirst R_foldedOwnerRecipeStep Saved
  let key := (projectSecond (prodBitEncoding N_foldedOwnerRecipeStep N_foldedOwnerRecipeStep) End_foldedOwnerRecipeStep).comp receipt
  let shore := (projectFirst B_foldedOwnerRecipeStep O).comp key
  let issued := (projectSecond B_foldedOwnerRecipeStep O).comp key
  let data := projectSecond R_foldedOwnerRecipeStep Saved
  let store := (projectFirst Store Input_foldedOwnerRecipeStep).comp data
  let input := (projectSecond Store Input_foldedOwnerRecipeStep).comp data
  let body := (projectFirst Body_foldedOwnerRecipeStep Tail).comp input
  let dataRows := (projectSecond Body_foldedOwnerRecipeStep Tail).comp input
  let index := (projectFirst Ref_foldedOwnerRecipeStep Rows_foldedOwnerRecipeStep).comp dataRows
  let roster := (projectSecond Ref_foldedOwnerRecipeStep Rows_foldedOwnerRecipeStep).comp dataRows
  let original := (projectFirst SS SS).comp roster
  let transported := (projectSecond SS SS).comp roster
  let printSlot := (projectSecond N_foldedOwnerRecipeStep CurrentBanks.printedSlotBits).comp
    (projectSecond N_foldedOwnerRecipeStep (prodBitEncoding N_foldedOwnerRecipeStep CurrentBanks.printedSlotBits))
  let gather := (bank.gatherSlotsProgram right left).comp ((mapFramedList printSlot).comp transported)
  let labels := (optionGetD Coordinate (none,none)).comp gather
  let rightKey := (projectFirst O O).comp labels
  let leftKey := (projectSecond O O).comp labels
  let assigned := (selectByBool O).comp (shore.fanout (rightKey.fanout leftKey))
  let surviving := (selectByBool O).comp (shore.fanout (leftKey.fanout rightKey))
  let orderedRefs := foldedIndexedCoefficientOwnersProgram.comp
    (((projectFirst rationalBodyGraftInputEncoding (listBitEncoding (prodBitEncoding N_foldedOwnerRecipeStep (prodBitEncoding N_foldedOwnerRecipeStep L_foldedOwnerRecipeStep)))).comp
        body).fanout index)
  let handles := (optionGetD L_foldedOwnerRecipeStep []).comp orderedRefs
  let found := ((optionIsSome L_foldedOwnerRecipeStep).comp orderedRefs).fanout ((optionIsSome Coordinate).comp gather)
  let both := andBoolProgram.comp found
  let agrees := sameOptionalNumberProgram.comp (assigned.fanout issued)
  let valid := andBoolProgram.comp (both.fanout agrees)
  let provenance := foldedOppositeSourcesProgram.comp (shore.fanout original)
  let source := (projectSecond foldedOwnerRecipeArchiveBits foldedOwnerSourceArchiveBits).comp store
  let allocation := foldedRetainedSourceProgram.comp ((surviving.fanout provenance).fanout source)
  let one := (projectFirst (optionBitEncoding (prodBitEncoding N_foldedOwnerRecipeStep N_foldedOwnerRecipeStep)) foldedOwnerSourceArchiveBits).comp allocation
  let newSource := (projectSecond (optionBitEncoding (prodBitEncoding N_foldedOwnerRecipeStep N_foldedOwnerRecipeStep))
      foldedOwnerSourceArchiveBits).comp allocation
  let vacant := constant Request (optionBitEncoding (prodBitEncoding N_foldedOwnerRecipeStep N_foldedOwnerRecipeStep)) none
  let slots := (selectByBool foldedOwnerVacuumRowBits).comp
    (shore.fanout ((vacant.fanout one).fanout (one.fanout vacant)))
  let row := receipt.fanout (body.fanout (handles.fanout (slots.fanout (provenance.fanout transported))))
  let variant := sumInl foldedOwnerRecipeRowBits (sumBitEncoding foldedRegionOwnerRecipeRowBits
      detachedOwnerRecipeRowBits)
  let record := (sumInr N_foldedOwnerRecipeStep foldedOwnerRecipeBodyEntryBits).comp (variant.comp row)
  let old := (projectFirst foldedOwnerRecipeArchiveBits foldedOwnerSourceArchiveBits).comp store
  let archive := (appendSingletonFramedList (foldedOwnerRecipeEntryBits)).comp (old.fanout record)
  let result := (optionSome Store).comp (archive.fanout newSource)
  exact (selectByBool Output_foldedOwnerRecipeStep).comp (valid.fanout (result.fanout (constant Request Output_foldedOwnerRecipeStep none)))

end SymPlGH.Record
