module

public import SymPlGH.Problem.Numbered.NumberedSweptRegionFold
public import SymPlGH.Problem.Swept.SweptRegionEntryBits
public import SymPlGH.Problem.Folded.FoldedLiveWindowCounted
/-!
# Count the cups and both shore sources of a swept region
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory

/-- Exact archive counts and a bit charge that can be added over
successive swept regions. Each region may add two source rows. -/
structure FoldedOwnerSweepGrowth (old next : FoldedOwnerArchives) (regions cups bits : ℕ) : Prop where
  earlier : old.1.HasEarlierReferences → next.1.HasEarlierReferences
  coefficients : old.1.1 <+: next.1.1
  sources : old.1.2 <+: next.1.2
  catalogue : old.2.2 <+: next.2.2
  atlas : next.2.1 = old.2.1
  coefficientCount : next.1.1.length = old.1.1.length+cups+regions
  sourceCount : next.1.2.length ≤ old.1.2.length+2*regions
  cupCount : next.2.2.length = old.2.2.length+cups
  charge : foldedOwnerArchiveLoad next ≤ foldedOwnerArchiveLoad old+bits

namespace FoldedOwnerSweepGrowth

/-- Unchanged archives grow by nothing. -/
theorem unchanged (old : FoldedOwnerArchives) : FoldedOwnerSweepGrowth old old 0 0 0 :=
  ⟨id,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl,by simp,by simp,by simp,by simp⟩

/-- Archive growth composes, with the counts added. -/
theorem trans {old mid next : FoldedOwnerArchives} {r s c d b e : ℕ}
    (first : FoldedOwnerSweepGrowth old mid r c b) (second : FoldedOwnerSweepGrowth mid next s d e) :
    FoldedOwnerSweepGrowth old next (r+s) (c+d) (b+e) := by
  refine ⟨second.earlier ∘ first.earlier,first.coefficients.trans second.coefficients,
    first.sources.trans second.sources,first.catalogue.trans second.catalogue,second.atlas.trans first.atlas,
    ?_,?_,?_,?_⟩
  · rw [second.coefficientCount,first.coefficientCount]
    omega
  · have a := first.sourceCount
    have z := second.sourceCount
    omega
  · rw [second.cupCount,first.cupCount,Nat.add_assoc]
  · have a := first.charge
    have z := second.charge
    omega

end FoldedOwnerSweepGrowth

abbrev N_numberedSweptRegionStepCharge := natBitEncoding
abbrev Body_numberedSweptRegionStepCharge := foldedRegionRecipeBodyBits
private abbrev Entry := foldedOwnerRecipeEntryBits
private abbrev Roster := listBitEncoding foldedVacuumSourceBits
private abbrev Store := foldedOwnerRecipeStoreBits
private abbrev Catalogue := foldedOwnerCupCatalogueBits

attribute [local irreducible] persistentFoldedSubdivisionCoefficientIndexProgram foldedSubdivisionWordRowsProgram

set_option maxRecDepth 2650 in
/-- The signed cups are allocated before the compound coefficient.
The two shore lists refer only to sources already in the store. -/
theorem appendSweptRegionOwnerRecipe_afterSubdivision
    (prior : FoldedSubdivisionCoefficientIndex) (window : FoldedSubdivisionWordInput)
    (input : SweptRegionOwnerRecipeInput) (width count budget : ℕ)
    (rosters : FoldedRegionRostersFit width count prior.1.1.2 input.2.1.1 input.2.1.2 input.2.2)
    (fits : sweptRegionOwnerEntryBitBound (Body_numberedSweptRegionStepCharge.size input.1) width count ≤ budget)
    (visits : (foldedOwnerWindowCupRows window).length ≤ budget)
    (widths : ∀ pair, some pair ∈ foldedOwnerWindowCupRows window → N_numberedSweptRegionStepCharge.size pair.1 ≤ budget ∧ N_numberedSweptRegionStepCharge.size pair.2 ≤ budget)
    (keys : N_numberedSweptRegionStepCharge.size (prior.2.1+prior.2.2.length+(foldedOwnerWindowCupRows window).length) ≤ budget) :
    let ready := persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,window)
    (∀ row ∈ input.1.2.1 ++ input.1.2.2.1, ∀ j ∈ row.2.2, j < ready.1.1.1.length) →
    FoldedOwnerSweepGrowth (prior.1.1,prior.2) (appendSweptRegionOwnerRecipe ready.1.1 input,ready.2)
      1 (foldedOwnerWindowCupRows window).length (foldedOwnerPersistentBitCharge budget) := by
  intro ready earlier
  let used := (foldedOwnerWindowCupRows window).length
  let store := ready.1.1
  let next := appendSweptRegionOwnerRecipe store input
  have readyExact := persistentFoldedSubdivisionCoefficientIndexProgram_run prior window
  obtain ⟨coefficientPrefix,source_read,_,atlas,cupPrefix⟩ :=
    persistentFoldedSubdivisionCoefficientIndexProgram_prefixes prior window
  change store.2 = prior.1.1.2 at source_read
  have stagedCount : store.1.length = prior.1.1.1.length+used := by
    change ready.1.1.1.length = _
    rw [show ready = _ from readyExact]
    simp only [List.length_append,List.length_mapIdx,used]
  have cupCount : ready.2.2.length = prior.2.2.length+used := by
    rw [show ready = _ from readyExact]
    exact List.length_append
  have localRosters : FoldedRegionRostersFit width count store.2 input.2.1.1 input.2.1.2 input.2.2 :=
    source_read.symm ▸ rosters
  obtain ⟨entryFits, right_fits, left_fits⟩ := appendSweptRegionOwnerRecipe_entryBits_le store input width count
      localRosters
  have rosterFits : foldedRegionVacuumRosterBitBound width count ≤ budget := by
    unfold sweptRegionOwnerEntryBitBound at fits
    omega
  have addresses : ∀ row ∈ input.2.1.1, row.2.1 < store.2.length :=
    fun row belongs => localRosters.earlier row (List.mem_append_left _ belongs)
  obtain ⟨coefficients,added,_⟩ := appendSweptRegionOwnerRecipe_atIndex store input
  obtain ⟨sources,sourceCount⟩ := sweptRegionRetainedSources_counts input.2.2 input.2.1.1 store.2
  change store.2 <+: next.2 at sources
  change next.2.length ≤ store.2.length+2 at sourceCount
  refine ⟨?_,coefficientPrefix.trans coefficients,?_,cupPrefix,atlas,?_,?_,cupCount,?_⟩
  · intro previous
    exact appendSweptRegionOwnerRecipe_hasEarlierReferences store input
      (persistentFoldedSubdivisionCoefficientIndexProgram_earlierReferences prior window previous)
      (fun row found => earlier row (List.mem_append_left _ found))
      (fun row found => earlier row (List.mem_append_right _ found)) addresses
  · rwa [← source_read]
  · exact added.trans (congrArg (fun n => n+1) stagedCount)
  · rwa [← source_read]
  · let entry : FoldedOwnerRecipeEntry :=
      .region (none,input.1,(sweptRegionRetainedSources input.2.2 input.2.1.1 store.2).1,input.2.1)
    have cupLeaves := persistentFoldedSubdivisionCoefficientIndexProgram_archiveCharge prior window budget keys
    have cupBits := persistentFoldedSubdivisionCoefficientIndexProgram_catalogueCharge prior window budget widths
    have ownerBits := appendSweptRegionOwnerRecipe_charge store input
    change Store.size store ≤ Store.size prior.1.1+4*(used*(budget+2)) at cupLeaves
    change Catalogue.size ready.2 ≤ Catalogue.size prior.2+2*(used*(3*budget+3)) at cupBits
    change Store.size next ≤ Store.size store+4*(Entry.size entry+1)+
      2*(Roster.size (input.2.1.1.filter (fun s => s.2.2.1 != false))+1)+
      2*(Roster.size (input.2.1.1.filter (fun s => s.2.2.1 != true))+1) at ownerBits
    have limitedEntry : Entry.size entry ≤ budget := entryFits.trans fits
    have limitedRight := right_fits.trans rosterFits
    have limitedLeft := left_fits.trans rosterFits
    have leaves := Nat.mul_le_mul_right (budget+2) visits
    have frames := Nat.mul_le_mul_right (3*budget+3) visits
    change used*(budget+2) ≤ _ at leaves
    change used*(3*budget+3) ≤ _ at frames
    change Store.size next+Catalogue.size ready.2 ≤ Store.size prior.1.1+Catalogue.size prior.2+
      foldedOwnerPersistentBitCharge budget
    rw [foldedOwnerPersistentBitCharge]
    nlinarith

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

attribute [local irreducible] numberedSweptRegionOwnerWriteProgram foldedRegionPrepareCutProgram

set_option maxRecDepth 2700 in
/-- Charge the actual owner write from its issued cup window.
Only the sealed archive and source rows enter the bound. -/
theorem numberedSweptRegionOwnerWriteProgram_counted (old next : NumberedFoldedReplayOwners)
    (window : FoldedSubdivisionWordInput) (cut : FoldedRegionPreparedCut)
    (sources : List FoldedVacuumSource × List FoldedVacuumSource) (labels : Option ℕ × Option ℕ)
    (ready : cut.1 = numberedFoldedCupWindowProgram.run (old,window))
    (gathered : (bank.gatherSlotsProgram right left).run (sources.2.map (fun row => row.2.2)) = some labels)
    (width count budget : ℕ)
    (rosters : FoldedRegionRostersFit width count old.1.1.1.2 sources.1 sources.2 labels)
    (fits : sweptRegionOwnerEntryBitBound (Body_numberedSweptRegionStepCharge.size cut.2.2.2) width count ≤ budget)
    (visits : (foldedOwnerWindowCupRows window).length ≤ budget)
    (widths : ∀ pair, some pair ∈ foldedOwnerWindowCupRows window → N_numberedSweptRegionStepCharge.size pair.1 ≤ budget ∧ N_numberedSweptRegionStepCharge.size pair.2 ≤ budget)
    (keys : N_numberedSweptRegionStepCharge.size (old.1.2.2.1+old.1.2.2.2.length+(foldedOwnerWindowCupRows window).length) ≤ budget)
    (earlier : ∀ row ∈ cut.2.2.2.2.1 ++ cut.2.2.2.2.2.1, ∀ j ∈ row.2.2, j < cut.1.1.1.1.length)
    (written : (numberedSweptRegionOwnerWriteProgram bank right left).run (old,cut,sources) = some next) :
    FoldedOwnerSweepGrowth old.1.archives next.1.archives
      1 (foldedOwnerWindowCupRows window).length (foldedOwnerPersistentBitCharge budget) := by
  rw [numberedSweptRegionOwnerWriteProgram_atGather bank right left old cut sources.1 sources.2 labels gathered,
    Option.some.injEq] at written
  subst next
  let prior := foldedCoefficientWindowPriorProgram.run (liveFoldedReplayOwnersCoefficients old.1,old.2)
  have cutRead : cut.1 = persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,window) :=
    ready.trans (numberedFoldedCupWindowProgram_run old window)
  let input : SweptRegionOwnerRecipeInput := (cut.2.2.2,sources,labels)
  have counted := appendSweptRegionOwnerRecipe_afterSubdivision prior window input width count budget
    rosters fits visits widths keys
  dsimp only at counted
  rw [← cutRead] at counted
  exact counted earlier

set_option maxRecDepth 2700 in
/-- Count exactly the archive actually emitted by the one-region
step, with the visited cup keys and both gathered shores. -/
theorem numberedSweptRegionOwnerStepProgram_counted (old next : NumberedFoldedReplayOwners)
    (command : NumberedSweptRegionCommand) (cut : FoldedRegionPreparedCut) (labels : Option ℕ × Option ℕ)
    (sealed : foldedRegionPrepareCutProgram.run (old,command.1) = some cut)
    (gathered : (bank.gatherSlotsProgram right left).run (command.2.2.map (fun row => row.2.2)) = some labels)
    (width count budget : ℕ)
    (rosters : FoldedRegionRostersFit width count old.1.1.1.2 command.2.1 command.2.2 labels)
    (fits : sweptRegionOwnerEntryBitBound (Body_numberedSweptRegionStepCharge.size cut.2.2.2) width count ≤ budget)
    (visits : (foldedOwnerWindowCupRows command.1.2.2).length ≤ budget)
    (widths : ∀ pair, some pair ∈ foldedOwnerWindowCupRows command.1.2.2 → N_numberedSweptRegionStepCharge.size pair.1 ≤ budget ∧ N_numberedSweptRegionStepCharge.size pair.2 ≤
        budget)
    (keys : N_numberedSweptRegionStepCharge.size (old.1.2.2.1+old.1.2.2.2.length+(foldedOwnerWindowCupRows command.1.2.2).length) ≤ budget)
    (earlier : ∀ row ∈ cut.2.2.2.2.1 ++ cut.2.2.2.2.2.1, ∀ j ∈ row.2.2, j < cut.1.1.1.1.length)
    (written : (numberedSweptRegionOwnerStepProgram bank right left).run (old,command) = some next) :
    FoldedOwnerSweepGrowth old.1.archives next.1.archives
      1 (foldedOwnerWindowCupRows command.1.2.2).length (foldedOwnerPersistentBitCharge budget) := by
  rw [numberedSweptRegionOwnerStepProgram_run,sealed,Option.bind_some] at written
  have ready := (foldedRegionPrepareCutProgram_atResult old command.1 cut sealed).1
  exact numberedSweptRegionOwnerWriteProgram_counted bank right left old next command.1.2.2 cut command.2 labels
    ready gathered width count budget rosters fits visits widths keys earlier written

end SymPlGH.Record
