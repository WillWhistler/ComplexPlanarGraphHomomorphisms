module

public import SymPlGH.Problem.PersistentFoldedSubdivisionCharge
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeCounted

/-!
# Count a fold together with its measured auxiliary cups

One selected physical clock may allocate several cup leaves before it
writes its folded coefficient. The source catalogue uses the original
chronological numbering throughout the two appends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

abbrev FoldedOwnerCupAppendCounted.Store := foldedOwnerRecipeStoreBits
open FoldedOwnerCupAppendCounted
abbrev N_foldedOwnerCupAppendCounted := natBitEncoding

set_option maxRecDepth 2100 in
/-- The measured window and its owned fold extend one store. Their
bit growth is the sum of the fresh leaf charge and the one fold
charge, and only the fold can add a source record. -/
theorem appendFoldedOwnerRecipe_afterPersistentSubdivision
    (prior : FoldedSubdivisionCoefficientIndex) (input : FoldedSubdivisionWordInput)
    (receipt : CheckerboardReplayOpenFoldReceipt) (body : RationalBodyGraftInput × List BodyEdit)
    (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ)
    (budget width : ℕ) (budgetWidth : budget ≤ width)
    (before : prior.1.1.HasEarlierReferences)
    (addressWidth : let rows := foldedSubdivisionWordRowsProgram.run input
      N_foldedOwnerCupAppendCounted.size (max prior.1.1.1.length prior.1.1.2.length+(rows.1++rows.2).length) ≤ width)
    (keyWidth : let rows := foldedSubdivisionWordRowsProgram.run input
      N_foldedOwnerCupAppendCounted.size (prior.2.1+prior.2.2.length+(rows.1++rows.2).length) ≤ width)
    (counted : let ready := persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,input)
      FoldedOwnerAppendCounts budget ready.1.1 receipt body handles original transported labels) :
    let rows := foldedSubdivisionWordRowsProgram.run input
    let visits := (rows.1++rows.2).length
    let ready := persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,input)
    let next := appendFoldedOwnerRecipe receipt ready.1.1 body handles original transported labels
    next.HasEarlierReferences ∧ prior.1.1.1 <+: next.1 ∧ prior.1.1.2 <+: next.2 ∧
      next.1.length = prior.1.1.1.length+visits+1 ∧
      next.2.length ≤ prior.1.1.2.length+1 ∧
      Store.size next ≤ Store.size prior.1.1 + 4*(visits*(width+2)) + foldedOwnerAppendBitCharge width := by
  intro rows visits ready next
  obtain ⟨coefficientPrefix, keptSources, _, _, _⟩ := persistentFoldedSubdivisionCoefficientIndexProgram_prefixes prior
      input
  have length : ready.1.1.1.length = prior.1.1.1.length+visits := by
    rw [show ready = _ from persistentFoldedSubdivisionCoefficientIndexProgram_run prior input]
    simp only [List.length_append,List.length_mapIdx,visits,rows]
  have sized : N_foldedOwnerCupAppendCounted.size (max ready.1.1.1.length ready.1.1.2.length) ≤ width := by
    apply (natBitEncoding_size_mono ?_).trans addressWidth
    apply max_le_iff.mpr
    constructor
    · rw [length]
      exact Nat.add_le_add_right (Nat.le_max_left ..) visits
    · rw [show ready.1.1.2 = prior.1.1.2 from keptSources]
      exact (Nat.le_max_right ..).trans (Nat.le_add_right ..)
  have prepared := persistentFoldedSubdivisionCoefficientIndexProgram_earlierReferences prior input before
  have priorRefs : ∀ row ∈ original, row.2.1 < ready.1.1.2.length :=
    fun row found => counted.sourceRefs row (List.mem_append_left _ found)
  have earlier := appendFoldedOwnerRecipe_hasEarlierReferences receipt ready.1.1 body handles original
    transported labels prepared counted.coefficient_refs priorRefs
  have coeff := appendFoldedOwnerRecipe_atIndex receipt ready.1.1 body handles original transported labels
  have src := appendFoldedOwnerRecipe_sourceCount receipt ready.1.1 body handles original transported labels
  have leaves := persistentFoldedSubdivisionCoefficientIndexProgram_archiveCharge prior input width keyWidth
  have folded := appendFoldedOwnerRecipe_charge_of_counts budget width ready.1.1 receipt body handles original
    transported labels counted budgetWidth sized
  refine ⟨earlier,coefficientPrefix.trans coeff.1,?_,?_,?_,?_⟩
  · exact (show prior.1.1.2 <+: ready.1.1.2 from keptSources.symm ▸ ⟨[],by simp⟩).trans src.1
  · exact coeff.2.1.trans (congrArg (·+1) length)
  · exact src.2.trans (le_of_eq (congrArg (fun a => a.length+1) keptSources))
  · exact folded.trans (Nat.add_le_add_right leaves _)

end SymPlGH.Record
