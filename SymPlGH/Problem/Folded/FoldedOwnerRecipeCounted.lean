module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeEarlierRefs
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeSize
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# Count the local folded-owner write

The measured body and receipt use their own framed words. A coefficient
entry or current occurrence keeps an address into the existing archive.
The bits needed for those references follow from the two archive counts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_foldedOwnerRecipeCounted := natBitEncoding
private abbrev Src := foldedVacuumSourceBits
private abbrev Roster := listBitEncoding Src
private abbrev Entry := optionBitEncoding (prodBitEncoding N_foldedOwnerRecipeCounted N_foldedOwnerRecipeCounted)

/-- Counts for a single emitted fold. Site names and bank keys are
read from the physical cut. Child and source addresses are earlier
archive entries. -/
structure FoldedOwnerAppendCounts (budget : ℕ) (previous : FoldedOwnerRecipeStore)
    (receipt : CheckerboardReplayOpenFoldReceipt) (body : RationalBodyGraftInput × List BodyEdit)
    (handles : List ℕ) (original transported : List FoldedVacuumSource)
    (labels : Option ℕ × Option ℕ) : Prop where
  receiptBits : checkerboardReplayOpenFoldReceiptBits.size receipt ≤ budget
  bodyBits : foldedOwnerRecipeBodyBits.size body ≤ budget
  coefficientCount : handles.length ≤ budget
  originalCount : original.length ≤ budget
  transportedCount : transported.length ≤ budget
  coefficient_refs : ∀ i ∈ handles, i < previous.1.length
  sourceRefs : ∀ row ∈ original ++ transported, row.2.1 < previous.2.length
  sourceTags : ∀ row ∈ original ++ transported,
    N_foldedOwnerRecipeCounted.size row.1 ≤ budget ∧ (optionBitEncoding N_foldedOwnerRecipeCounted).size row.2.2.2 ≤ budget+1
  bankNumbers : ∀ i, labels.1 = some i ∨ labels.2 = some i → N_foldedOwnerRecipeCounted.size i ≤ budget

/-- The represented update at the selected physical row. -/
inductive FoldedOwnerCountedWrite (budget : ℕ) (previous : FoldedOwnerRecipeStore) :
    FoldedOwnerRecipeStore → Prop
  | unchanged : FoldedOwnerCountedWrite budget previous previous
  | append (receipt : CheckerboardReplayOpenFoldReceipt) (body : RationalBodyGraftInput × List BodyEdit)
      (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ)
      (counted : FoldedOwnerAppendCounts budget previous receipt body handles original transported labels) :
      FoldedOwnerCountedWrite budget previous
        (appendFoldedOwnerRecipe receipt previous body handles original transported labels)

/-- Uniform per-fold allowance, including all framed separators. -/
def foldedOwnerAppendBitCharge (width : ℕ) : ℕ := 512*(width+1)^2

private theorem retainedVacuumEntry_size (source : FoldedOwnerSourceArchive)
    (selected : Option ℕ) (rows : List FoldedVacuumSource) (width : ℕ)
    (fresh : N_foldedOwnerRecipeCounted.size source.length ≤ width)
    (assigned : ∀ j, selected = some j → N_foldedOwnerRecipeCounted.size j ≤ width)
    (earlier : ∀ row ∈ rows, N_foldedOwnerRecipeCounted.size row.2.1 ≤ width) :
    Entry.size (foldedRetainedSourceProgram.run ((selected,rows),source)).1 ≤ 3*width+2 := by
  rw [foldedRetainedSourceProgram_run]
  cases selected with
  | none =>
    change Entry.size none ≤ _
    simp only [Entry,optionBitEncoding_size_none]
    omega
  | some label =>
    have bounded := assigned label rfl
    rcases rows with _ | ⟨first,_ | ⟨second,tail⟩⟩
    · change Entry.size none ≤ _
      simp only [Entry,optionBitEncoding_size_none]
      omega
    · have atFirst := earlier first (List.mem_cons_self ..)
      change Entry.size (some (first.2.1,label)) ≤ _
      simp only [Entry,optionBitEncoding_size_some,prodBitEncoding_size]
      omega
    · change Entry.size (some (source.length,label)) ≤ _
      simp only [Entry,optionBitEncoding_size_some,prodBitEncoding_size]
      omega

private theorem packedPairSize_le {A B : Type} (a : BitEncoding A) (b : BitEncoding B)
    (x : A) (y : B) {left right : ℕ} (hx : a.size x ≤ left) (hy : b.size y ≤ right) :
    (prodBitEncoding a b).size (x,y) ≤ 2*left+1+right := by
  rw [prodBitEncoding_size]
  change 2*a.size x+1+b.size y ≤ _
  omega

set_option maxRecDepth 1900 in
/-- Charge one fold to its literal receipt, body and rosters. The
archive count supplies a common binary width for its addressed reads. -/
theorem appendFoldedOwnerRecipe_charge_of_counts
    (budget width : ℕ) (store : FoldedOwnerRecipeStore)
    (receipt : CheckerboardReplayOpenFoldReceipt) (body : RationalBodyGraftInput × List BodyEdit)
    (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ)
    (counted : FoldedOwnerAppendCounts budget store receipt body handles original transported labels)
    (local_width : budget ≤ width)
    (addressWidth : N_foldedOwnerRecipeCounted.size (max store.1.length store.2.length) ≤ width) :
    foldedOwnerRecipeStoreBits.size (appendFoldedOwnerRecipe receipt store body handles original transported labels) ≤
      foldedOwnerRecipeStoreBits.size store + foldedOwnerAppendBitCharge width := by
  let frame := 2 * (width * (5*width+8)+1)
  let opposite := original.filter (fun row => row.2.2.1 != receipt.2.1)
  let selected := if receipt.2.1 then labels.2 else labels.1
  let source := foldedRetainedSourceProgram.run ((selected,opposite),store.2)
  let slot : FoldedOwnerVacuumRow := if receipt.2.1 then (none,source.1) else (source.1,none)
  let row : FoldedOwnerRecipeRow := (receipt,body,handles,slot,opposite,transported)
  have priorCoefficient (i : ℕ) (found : i ∈ handles) : N_foldedOwnerRecipeCounted.size i ≤ width :=
    (natBitEncoding_size_mono ((counted.coefficient_refs i found).le.trans (Nat.le_max_left ..))).trans addressWidth
  have priorSource (value : FoldedVacuumSource) (found : value ∈ original ++ transported) :
      N_foldedOwnerRecipeCounted.size value.2.1 ≤ width :=
    (natBitEncoding_size_mono ((counted.sourceRefs value found).le.trans (Nat.le_max_right ..))).trans addressWidth
  have boundedRow (value : FoldedVacuumSource) (found : value ∈ original ++ transported) :
      Src.size value ≤ 5*width+7 := by
    have old := priorSource value found
    obtain ⟨site,number⟩ := counted.sourceTags value found
    change (prodBitEncoding N_foldedOwnerRecipeCounted (prodBitEncoding N_foldedOwnerRecipeCounted CurrentBanks.printedSlotBits)).size value ≤ _
    simp only [CurrentBanks.printedSlotBits,prodBitEncoding_size,boolBitEncoding_size]
    change (optionBitEncoding natBitEncoding).size value.2.2.2 ≤ budget+1 at number
    omega
  have listCap {A : Type} (bits : BitEncoding A) (values : List A)
      (number : values.length ≤ width) (coded : ∀ value ∈ values, bits.size value ≤ 5*width+7) :
      (listBitEncoding bits).size values ≤ frame := by
    apply (listBitEncoding_size_le bits values (5*width+7) coded).trans
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ number) _)
  have handleBits : (listBitEncoding N_foldedOwnerRecipeCounted).size handles ≤ frame :=
    listCap N_foldedOwnerRecipeCounted handles (counted.coefficientCount.trans local_width) (fun i found => by
      have prior := priorCoefficient i found
      omega)
  have oppositeBits : Roster.size opposite ≤ frame :=
    listCap Src opposite
      (((List.filter_sublist (l := original)).length_le.trans counted.originalCount).trans local_width)
      (fun value found => boundedRow value (List.mem_append_left _ (List.mem_filter.mp found).1))
  have transportedBits : Roster.size transported ≤ frame :=
    listCap Src transported (counted.transportedCount.trans local_width)
      (fun value found => boundedRow value (List.mem_append_right _ found))
  have selectedBits (i : ℕ) (found : selected = some i) : N_foldedOwnerRecipeCounted.size i ≤ width := by
    apply (counted.bankNumbers i ?_).trans local_width
    rcases h : receipt.2.1 with _ | _
    · exact Or.inl (by simpa only [selected,h,Bool.false_eq_true,ite_false] using found)
    · exact Or.inr (by simpa only [selected,h,ite_true] using found)
  have retained : Entry.size source.1 ≤ 3*width+2 :=
    retainedVacuumEntry_size store.2 selected opposite width
      ((natBitEncoding_size_mono (Nat.le_max_right ..)).trans addressWidth) selectedBits
      (fun value found => priorSource value (List.mem_append_left _ (List.mem_filter.mp found).1))
  have slotBits : foldedOwnerVacuumRowBits.size slot ≤ 9*width+7 := by
    unfold foldedOwnerVacuumRowBits
    simp only [Entry] at retained
    rcases shore : receipt.2.1 with _ | _
    · change (prodBitEncoding Entry Entry).size slot ≤ _
      simp only [slot,shore,Bool.false_eq_true,ite_false,prodBitEncoding_size,optionBitEncoding_size_none,Entry]
      omega
    · change (prodBitEncoding Entry Entry).size slot ≤ _
      simp only [slot,shore,ite_true,prodBitEncoding_size,optionBitEncoding_size_none,Entry]
      omega
  have receiptBits := counted.receiptBits.trans local_width
  have bodyBits := counted.bodyBits.trans local_width
  have rowBits : foldedOwnerRecipeRowBits.size row ≤ 5*frame+22*width+19 := by
    let rosters := prodBitEncoding Roster Roster
    let slots := prodBitEncoding foldedOwnerVacuumRowBits rosters
    let children := prodBitEncoding (listBitEncoding N_foldedOwnerRecipeCounted) slots
    let measured := prodBitEncoding foldedOwnerRecipeBodyBits children
    let whole := prodBitEncoding checkerboardReplayOpenFoldReceiptBits measured
    have fitRosters := packedPairSize_le Roster Roster opposite transported oppositeBits transportedBits
    have fitSlots := packedPairSize_le foldedOwnerVacuumRowBits rosters slot
      (opposite,transported) slotBits fitRosters
    have fitChildren := packedPairSize_le (listBitEncoding N_foldedOwnerRecipeCounted) slots handles
      (slot,opposite,transported) handleBits fitSlots
    have fitBody := packedPairSize_le foldedOwnerRecipeBodyBits children body
      (handles,slot,opposite,transported) bodyBits fitChildren
    have fitAll := packedPairSize_le checkerboardReplayOpenFoldReceiptBits measured receipt
      (body,handles,slot,opposite,transported) receiptBits fitBody
    change whole.size (receipt,body,handles,slot,opposite,transported) ≤ _
    apply fitAll.trans
    omega
  have delta := appendFoldedOwnerRecipe_charge receipt store body handles original transported labels
  change foldedOwnerRecipeStoreBits.size (appendFoldedOwnerRecipe receipt store body handles original transported
      labels) ≤
    foldedOwnerRecipeStoreBits.size store + 4*(foldedOwnerRecipeRowBits.size row+3) +
        2*(Roster.size opposite+1) at delta
  have frameCharge : 22*frame+88*width+90 ≤ foldedOwnerAppendBitCharge width := by
    dsimp only [frame,foldedOwnerAppendBitCharge]
    nlinarith
  omega

end SymPlGH.Record
