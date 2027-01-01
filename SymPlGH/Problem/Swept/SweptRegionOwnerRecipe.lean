module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeArchive
public import SymPlGH.Problem.Swept.SweptRegionRetainedSources

/-!
# Record the complete old-only coefficient of a swept region
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2350

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The input of the swept region owner recipe: the region recipe body, the vacuum sources on the
    two shores, and the optional labels. -/
abbrev SweptRegionOwnerRecipeInput := FoldedRegionRecipeBody ×
  ((List FoldedVacuumSource × List FoldedVacuumSource) × (Option ℕ × Option ℕ))

abbrev N_sweptRegionOwnerRecipe := natBitEncoding
abbrev SweptRegionOwnerRecipe.O := optionBitEncoding N_sweptRegionOwnerRecipe
open SweptRegionOwnerRecipe
abbrev SweptRegionOwnerRecipe.Labels := prodBitEncoding O O
abbrev SweptRegionOwnerRecipe.Roster := listBitEncoding foldedVacuumSourceBits
abbrev Rows_sweptRegionOwnerRecipe := prodBitEncoding Roster Roster
abbrev Payload_sweptRegionOwnerRecipe := prodBitEncoding Rows_sweptRegionOwnerRecipe Labels
abbrev Body_sweptRegionOwnerRecipe := foldedRegionRecipeBodyBits
abbrev SweptRegionOwnerRecipe.Store := foldedOwnerRecipeStoreBits
abbrev SweptRegionOwnerRecipe.Sources := foldedOwnerSourceArchiveBits
abbrev SweptRegionOwnerRecipe.Archive := foldedOwnerRecipeArchiveBits
abbrev Entry_sweptRegionOwnerRecipe := foldedOwnerRecipeEntryBits

/-- The bit encoding of `SweptRegionOwnerRecipeInput`, as pairs of `Body` and `Payload`. -/
abbrev sweptRegionOwnerRecipeInputBits : BitEncoding SweptRegionOwnerRecipeInput :=
  prodBitEncoding Body_sweptRegionOwnerRecipe Payload_sweptRegionOwnerRecipe

/-- Retain the two exposed banks and their original input rosters
with the complete sealed body. -/
def appendSweptRegionOwnerRecipe (store : FoldedOwnerRecipeStore) (input : SweptRegionOwnerRecipeInput) :
    FoldedOwnerRecipeStore :=
  let sources := sweptRegionRetainedSources input.2.2 input.2.1.1 store.2
  (store.1 ++ [.region (none,input.1,sources.1,input.2.1)],sources.2)

attribute [local irreducible] sweptRegionRetainedSourcesProgram

/-- The polynomial-time program sending `(store,input)` to `appendSweptRegionOwnerRecipe store
    input`. -/
def appendSweptRegionOwnerRecipeProgram : Program (FoldedOwnerRecipeStore × SweptRegionOwnerRecipeInput)
    FoldedOwnerRecipeStore (prodBitEncoding Store sweptRegionOwnerRecipeInputBits) Store := by
  let shape := prodBitEncoding Store sweptRegionOwnerRecipeInputBits
  let store := projectFirst Store sweptRegionOwnerRecipeInputBits
  let request := projectSecond Store sweptRegionOwnerRecipeInputBits
  let body := (projectFirst Body_sweptRegionOwnerRecipe Payload_sweptRegionOwnerRecipe).comp request
  let payload := (projectSecond Body_sweptRegionOwnerRecipe Payload_sweptRegionOwnerRecipe).comp request
  let rows := (projectFirst Rows_sweptRegionOwnerRecipe Labels).comp payload
  let labels := (projectSecond Rows_sweptRegionOwnerRecipe Labels).comp payload
  let original := (projectFirst Roster Roster).comp rows
  let earlier := (projectSecond Archive Sources).comp store
  let allocated := sweptRegionRetainedSourcesProgram.comp (labels.fanout (original.fanout earlier))
  let slots := (projectFirst foldedOwnerVacuumRowBits Sources).comp allocated
  let nextSources := (projectSecond foldedOwnerVacuumRowBits Sources).comp allocated
  let detached := constant shape (optionBitEncoding checkerboardReplayOpenFoldReceiptBits) none
  let row := detached.fanout (body.fanout (slots.fanout rows))
  let region := (sumInl foldedRegionOwnerRecipeRowBits detachedOwnerRecipeRowBits).comp row
  let entry := (sumInr N_sweptRegionOwnerRecipe foldedOwnerRecipeBodyEntryBits).comp
    ((sumInr foldedOwnerRecipeRowBits (sumBitEncoding foldedRegionOwnerRecipeRowBits detachedOwnerRecipeRowBits)).comp
        region)
  let next := (appendSingletonFramedList Entry_sweptRegionOwnerRecipe).comp (((projectFirst Archive Sources).comp store).fanout entry)
  exact next.fanout nextSources

/-- The append program computes the store with the swept region recipe appended. -/
theorem appendSweptRegionOwnerRecipeProgram_run (store : FoldedOwnerRecipeStore) (input : SweptRegionOwnerRecipeInput) :
    appendSweptRegionOwnerRecipeProgram.run (store,input) = appendSweptRegionOwnerRecipe store input := by
  simp only [appendSweptRegionOwnerRecipeProgram,appendSweptRegionOwnerRecipe,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,constant_run,sumInl_run,sumInr_run,appendSingletonFramedList_run,
    sweptRegionRetainedSourcesProgram_run,FoldedOwnerRecipeEntry.region]

/-- The fresh handle denotes the actual same body, bank pair and
ordered source rosters that were assembled at the measured cut. -/
theorem appendSweptRegionOwnerRecipe_atIndex (store : FoldedOwnerRecipeStore) (input : SweptRegionOwnerRecipeInput) :
    let sources := sweptRegionRetainedSources input.2.2 input.2.1.1 store.2
    let entry : FoldedOwnerRecipeEntry := .region (none,input.1,sources.1,input.2.1)
    let next := appendSweptRegionOwnerRecipe store input
    store.1 <+: next.1 ∧ next.1.length = store.1.length+1 ∧ next.1[store.1.length]? = some entry := by
  intro sources entry next
  change store.1 <+: store.1 ++ [entry] ∧ (store.1 ++ [entry]).length = store.1.length+1 ∧
    (store.1 ++ [entry])[store.1.length]? = some entry
  exact ⟨List.prefix_append _ _,by simp,by simp⟩

end SymPlGH.Record
