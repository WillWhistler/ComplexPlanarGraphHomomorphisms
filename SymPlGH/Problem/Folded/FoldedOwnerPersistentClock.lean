module

public import SymPlGH.Problem.Folded.FoldedOwnerCupAppendCounted

/-!
# Count persistent owner and cup archives along physical clocks

A folded cut appends its measured cups and one region recipe.
A swept move may append several coefficients, cups and sources.
The local allowance covers the complete batch on the one cut.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2300

namespace SymPlGH.Record

open SymPlGH

/-- The immutable atlas boundary followed by the entered signed cups. -/
abbrev FoldedOwnerCupCatalogue := ℕ × List (Option FoldedSubdivisionCupWords)

/-- The bit encoding of `FoldedOwnerCupCatalogue`. -/
abbrev foldedOwnerCupCatalogueBits : BitEncoding FoldedOwnerCupCatalogue :=
  prodBitEncoding natBitEncoding (listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits))

/-- The two chronological archives and the persistent cup catalogue. -/
abbrev FoldedOwnerArchives := FoldedOwnerRecipeStore × FoldedOwnerCupCatalogue

/-- The encoded size of the owner archives. -/
abbrev foldedOwnerArchiveLoad (archives : FoldedOwnerArchives) : ℕ :=
  foldedOwnerRecipeStoreBits.size archives.1 + foldedOwnerCupCatalogueBits.size archives.2

abbrev N_foldedOwnerPersistentClock := natBitEncoding

/-- The exact cut and midpoint frames printed for this window. -/
abbrev foldedOwnerWindowCupRows (input : FoldedSubdivisionWordInput) : List (Option FoldedSubdivisionCupWords) :=
  let written := foldedSubdivisionWordRowsProgram.run input
  written.1 ++ written.2

/-- One allowance covers the bit growth of both immutable archives. -/
def foldedOwnerPersistentBitCharge (width : ℕ) : ℕ := 544*(width+1)^2

/-- The persistent bit charge is monotone. -/
theorem foldedOwnerPersistentBitCharge_mono {a b : ℕ} (le : a ≤ b) :
    foldedOwnerPersistentBitCharge a ≤ foldedOwnerPersistentBitCharge b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)

/-- A local write preserves all archive prefixes. A measured
batch counts its compound coefficients, signed cups and sources. -/
inductive FoldedOwnerPersistentWrite (budget : ℕ) (previous : FoldedOwnerArchives) :
    FoldedOwnerArchives → Prop
  | unchanged : FoldedOwnerPersistentWrite budget previous previous
  | folded (index : List (Option ℕ)) (input : FoldedSubdivisionWordInput)
      (receipt : CheckerboardReplayOpenFoldReceipt) (body : RationalBodyGraftInput × List BodyEdit)
      (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ)
      (visits : (foldedOwnerWindowCupRows input).length ≤ budget)
      (wordWidths : ∀ pair, some pair ∈ foldedOwnerWindowCupRows input → N_foldedOwnerPersistentClock.size pair.1 ≤ budget ∧ N_foldedOwnerPersistentClock.size pair.2 ≤
          budget)
      (counted : FoldedOwnerAppendCounts budget
        (persistentFoldedSubdivisionCoefficientIndexProgram.run (((previous.1,index),previous.2),input)).1.1
        receipt body handles original transported labels) :
      FoldedOwnerPersistentWrite budget previous
        (let ready := persistentFoldedSubdivisionCoefficientIndexProgram.run (((previous.1,index),previous.2),input);
         (appendFoldedOwnerRecipe receipt ready.1.1 body handles original transported labels,ready.2))

  | countedBatch (next : FoldedOwnerArchives) (owners count : ℕ) (visits : count ≤ budget)
      (writes : owners+count ≤ budget+1)
      (earlier : previous.1.HasEarlierReferences → next.1.HasEarlierReferences)
      (coefficientPrefix : previous.1.1 <+: next.1.1) (sourcePrefix : previous.1.2 <+: next.1.2)
      (cupPrefix : previous.2.2 <+: next.2.2) (atlas : next.2.1 = previous.2.1)
      (coefficients : next.1.1.length = previous.1.1.length+count+owners)
      (sources : next.1.2.length ≤ previous.1.2.length+(budget+1)) (cups : next.2.2.length = previous.2.2.length+count)
      (paid : foldedOwnerArchiveLoad next ≤ foldedOwnerArchiveLoad previous+foldedOwnerPersistentBitCharge budget) :
      FoldedOwnerPersistentWrite budget previous next

/-- The earlier-reference law and the exact counts of the two kinds
of leaf births after a given number of physical moves. -/
structure FoldedOwnerPersistentClock (seed : FoldedOwnerArchives) (clock budget width : ℕ)
    (archives : FoldedOwnerArchives) : Prop where
  earlier : archives.1.HasEarlierReferences
  coefficients : seed.1.1 <+: archives.1.1
  sourceRows : seed.1.2 <+: archives.1.2
  cupRows : seed.2.2 <+: archives.2.2
  atlas : archives.2.1 = seed.2.1
  arrivals : ∃ owners cups : ℕ, owners+cups ≤ clock*(budget+1) ∧ cups ≤ clock*budget ∧
    archives.1.1.length = seed.1.1.length+owners+cups ∧ archives.1.2.length ≤ seed.1.2.length+clock*(budget+1) ∧
    archives.2.2.length = seed.2.2.length+cups
  bits : foldedOwnerArchiveLoad archives ≤ foldedOwnerArchiveLoad seed+clock*foldedOwnerPersistentBitCharge width

/-- A seed with earlier references starts a persistent owner clock. -/
theorem FoldedOwnerPersistentClock.start (seed : FoldedOwnerArchives) (budget width : ℕ)
    (earlier : seed.1.HasEarlierReferences) : FoldedOwnerPersistentClock seed 0 budget width seed :=
  ⟨earlier,⟨[],by simp⟩,⟨[],by simp⟩,⟨[],by simp⟩,rfl,⟨0,0,by simp⟩,by simp⟩

private theorem FoldedOwnerPersistentClock.advance_batch {seed previous next : FoldedOwnerArchives}
    {clock budget width added count : ℕ} (current : FoldedOwnerPersistentClock seed clock budget width previous)
    (visits : count ≤ budget) (writes : added+count ≤ budget+1)
    (earlier : next.1.HasEarlierReferences)
    (coefficientPrefix : previous.1.1 <+: next.1.1) (sourcePrefix : previous.1.2 <+: next.1.2)
    (cupPrefix : previous.2.2 <+: next.2.2) (atlas : next.2.1 = previous.2.1)
    (coefficients : next.1.1.length = previous.1.1.length+count+added)
    (sources : next.1.2.length ≤ previous.1.2.length+(budget+1)) (cups : next.2.2.length = previous.2.2.length+count)
    (paid : foldedOwnerArchiveLoad next ≤ foldedOwnerArchiveLoad previous+foldedOwnerPersistentBitCharge width) :
    FoldedOwnerPersistentClock seed (clock+1) budget width next := by
  obtain ⟨owners,cupCount,ownerBound,cupBound,coefficientCount,sourceCount,oldCups⟩ := current.arrivals
  refine ⟨earlier,current.coefficients.trans coefficientPrefix,current.sourceRows.trans sourcePrefix,
    current.cupRows.trans cupPrefix,atlas.trans current.atlas,
    ⟨owners+added,cupCount+count,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [Nat.add_mul,Nat.one_mul]
    omega
  · rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add cupBound visits
  · omega
  · rw [Nat.add_mul,Nat.one_mul]
    omega
  · omega
  · rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
    exact paid.trans (Nat.add_le_add_right current.bits _)

private theorem combinedWindowCharge_le (width count : ℕ) (fits : count ≤ width) :
    4*(count*(width+2))+foldedOwnerAppendBitCharge width+2*(count*(3*width+3)) ≤
      foldedOwnerPersistentBitCharge width := by
  have leaves := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (width+2) fits)
  have cups := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (3*width+3) fits)
  calc
    _ ≤ 4*(width*(width+2))+foldedOwnerAppendBitCharge width+2*(width*(3*width+3)) :=
      Nat.add_le_add (Nat.add_le_add_right leaves _) cups
    _ ≤ _ := by
      rw [foldedOwnerAppendBitCharge,foldedOwnerPersistentBitCharge]
      nlinarith

attribute [local irreducible] persistentFoldedSubdivisionCoefficientIndexProgram foldedSubdivisionWordRowsProgram

/-- Counts from the seed and this clock bound the newly appended
coefficient and source addresses and the catalogue keys. -/
theorem FoldedOwnerPersistentClock.advance {seed previous next : FoldedOwnerArchives} {clock budget width : ℕ}
    (current : FoldedOwnerPersistentClock seed clock budget width previous)
    (write : FoldedOwnerPersistentWrite budget previous next)
    (budgetWidth : budget ≤ width)
    (references : N_foldedOwnerPersistentClock.size (max seed.1.1.length seed.1.2.length+(clock+1)*(budget+1)) ≤ width)
    (cupKeys : N_foldedOwnerPersistentClock.size (seed.2.1+seed.2.2.length+(clock+1)*budget) ≤ width) :
    FoldedOwnerPersistentClock seed (clock+1) budget width next := by
  obtain ⟨folds,cups,foldBound,cupBound,coefficientCount,sourceCount,oldCups⟩ := current.arrivals
  cases write with
  | unchanged =>
    refine ⟨current.earlier,current.coefficients,current.sourceRows,current.cupRows,current.atlas,
      ⟨folds,cups,foldBound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
        cupBound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
        coefficientCount,sourceCount.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),oldCups⟩,?_⟩
    exact current.bits.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
  | countedBatch next owners count visits writes earlier coefficientPrefix sourcePrefix cupPrefix atlas
        coefficients sources cups paid =>
    exact current.advance_batch visits writes (earlier current.earlier) coefficientPrefix sourcePrefix cupPrefix atlas
      coefficients sources cups (paid.trans (Nat.add_le_add_left (foldedOwnerPersistentBitCharge_mono budgetWidth) _))
  | folded index input receipt body handles original transported labels visits wordWidths counted =>
    let count := (foldedOwnerWindowCupRows input).length
    let prep : FoldedSubdivisionCoefficientIndex := ((previous.1,index),previous.2)
    let ready := persistentFoldedSubdivisionCoefficientIndexProgram.run (prep,input)
    let next := appendFoldedOwnerRecipe receipt ready.1.1 body handles original transported labels
    have visited : count ≤ budget := visits
    have clockCount : (clock+1)*(budget+1) = clock*(budget+1)+budget+1 := by ring
    have newReferences : N_foldedOwnerPersistentClock.size (max previous.1.1.length previous.1.2.length+count) ≤ width := by
      apply (natBitEncoding_size_mono ?_).trans references
      rw [← max_add_add_right,max_le_iff,clockCount]
      constructor
      · have base : seed.1.1.length ≤ max seed.1.1.length seed.1.2.length := Nat.le_max_left ..
        omega
      · have base : seed.1.2.length ≤ max seed.1.1.length seed.1.2.length := Nat.le_max_right ..
        omega
    have newKeys : N_foldedOwnerPersistentClock.size (previous.2.1+previous.2.2.length+count) ≤ width := by
      apply (natBitEncoding_size_mono ?_).trans cupKeys
      rw [current.atlas,oldCups,Nat.add_mul,Nat.one_mul]
      omega
    obtain ⟨earlier,coeff,src,newCoeff,newSrc,storePaid⟩ := appendFoldedOwnerRecipe_afterPersistentSubdivision
      prep input receipt body handles original transported labels budget width budgetWidth current.earlier
      newReferences newKeys counted
    obtain ⟨_,_,_,atlas,cupRows⟩ := persistentFoldedSubdivisionCoefficientIndexProgram_prefixes prep input
    have newCups : ready.2.2.length = previous.2.2.length+count := by
      rw [show ready = _ from persistentFoldedSubdivisionCoefficientIndexProgram_run prep input]
      exact List.length_append
    have cupPaid := persistentFoldedSubdivisionCoefficientIndexProgram_catalogueCharge prep input width (by
      dsimp only
      intro pair found
      obtain ⟨a,b⟩ := wordWidths pair found
      exact ⟨a.trans budgetWidth,b.trans budgetWidth⟩)
    have charge := combinedWindowCharge_le width count (visited.trans budgetWidth)
    have newSourceCount : next.2.length ≤ previous.1.2.length+1 := newSrc
    apply current.advance_batch (count := count) (added := 1) visited (by omega) earlier coeff src cupRows atlas newCoeff
      (newSourceCount.trans (Nat.add_le_add_left (show 1 ≤ budget+1 by omega) _)) newCups
    change foldedOwnerRecipeStoreBits.size next+foldedOwnerCupCatalogueBits.size ready.2 ≤
      foldedOwnerRecipeStoreBits.size previous.1+foldedOwnerCupCatalogueBits.size previous.2+
        foldedOwnerPersistentBitCharge width
    change foldedOwnerRecipeStoreBits.size next ≤
      foldedOwnerRecipeStoreBits.size previous.1+4*(count*(width+2))+foldedOwnerAppendBitCharge width at storePaid
    change foldedOwnerCupCatalogueBits.size ready.2 ≤
      foldedOwnerCupCatalogueBits.size previous.2+2*(count*(3*width+3)) at cupPaid
    omega

end SymPlGH.Record
