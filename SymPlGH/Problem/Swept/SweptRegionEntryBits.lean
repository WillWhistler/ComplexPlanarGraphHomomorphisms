module

public import SymPlGH.Problem.Swept.SweptRegionOwnerCharge

/-!
# Measure the exact row saved by a two-shore sweep
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2500

namespace SymPlGH.Record

open SymPlGH

abbrev N_sweptRegionEntryBits := natBitEncoding
abbrev Body_sweptRegionEntryBits := foldedRegionRecipeBodyBits
private abbrev Maybe := optionBitEncoding (prodBitEncoding N_sweptRegionEntryBits N_sweptRegionEntryBits)
private abbrev Slot := foldedOwnerVacuumRowBits
abbrev SweptRegionEntryBits.Roster := listBitEncoding foldedVacuumSourceBits
open SweptRegionEntryBits
abbrev SweptRegionEntryBits.Entry := foldedOwnerRecipeEntryBits
private abbrev Receipt := optionBitEncoding checkerboardReplayOpenFoldReceiptBits
abbrev NextAddress := N_sweptRegionEntryBits.size (1 : ℕ)+1

/-- Both occupied shores may use the two immediately following
source addresses. Each source key has the fixed bank width. -/
def sweptRegionOwnerEntryBitBound (bodyBits width count : ℕ) : ℕ :=
  2*bodyBits+18*width+12*NextAddress+23+3*foldedRegionVacuumRosterBitBound width count

/-- When the region rosters fit, the swept region entry and its two retained rosters are within
    their bit bounds. -/
theorem appendSweptRegionOwnerRecipe_entryBits_le
    (store : FoldedOwnerRecipeStore) (input : SweptRegionOwnerRecipeInput) (width count : ℕ)
    (rosters : FoldedRegionRostersFit width count store.2 input.2.1.1 input.2.1.2 input.2.2) :
    let body := input.1
    let original := input.2.1.1
    let transported := input.2.1.2
    let labels := input.2.2
    let source := sweptRegionRetainedSources labels original store.2
    let entry : FoldedOwnerRecipeEntry := .region (none,body,source.1,original,transported)
    Entry.size entry ≤ sweptRegionOwnerEntryBitBound (Body_sweptRegionEntryBits.size body) width count ∧
      Roster.size (original.filter (fun row => row.2.2.1 != false)) ≤ foldedRegionVacuumRosterBitBound width count ∧
      Roster.size (original.filter (fun row => row.2.2.1 != true)) ≤ foldedRegionVacuumRosterBitBound width count := by
  intro body original transported labels source entry
  have included (side : Bool) (row : FoldedVacuumSource) (present : row ∈ original.filter (fun r => r.2.2.1 != side)) :
      row ∈ original ++ transported := List.mem_append_left _ (List.mem_filter.mp present).1
  have foldedRoster (side : Bool) : Roster.size (original.filter (fun row => row.2.2.1 != side)) ≤
      foldedRegionVacuumRosterBitBound width count :=
    rosters.listBits_le _ ((List.filter_sublist (l := original)).length_le.trans rosters.originalCount) (included side)
  have before := rosters.listBits_le original rosters.originalCount (fun row found => List.mem_append_left _ found)
  have after := rosters.listBits_le transported rosters.transportedCount (fun row found =>
      List.mem_append_right _ found)
  have localRefs : ∀ row ∈ original, row.2.1 < store.2.length :=
    fun row found => rosters.earlier row (List.mem_append_left _ found)
  have sourceSize : source.2.length ≤ store.2.length+2 :=
    (sweptRegionRetainedSources_counts labels original store.2).2
  have slotBits (val : Option (ℕ × ℕ))
      (reads : ∀ s, val = some s →
        (labels.1 = some s.2 ∨ labels.2 = some s.2) ∧ ∃ row, source.2[s.1]? = some row) :
      Maybe.size val ≤ 3*width+2*NextAddress+2 := by
    cases val with
    | none => rw [optionBitEncoding_size_none]; omega
    | some s =>
      obtain ⟨bank,row,atRow⟩ := reads s rfl
      have bound : s.1 < source.2.length := (List.getElem?_eq_some_iff.mp atRow).1
      have ordinal : s.1 ≤ store.2.length+1 := by omega
      have widthAddress := (natBitEncoding_size_mono ordinal).trans
        ((natBitEncoding_size_add_le store.2.length 1).trans
            (Nat.add_le_add_right (Nat.add_le_add_right rosters.archiveWidth _) _))
      have widthKey := rosters.selected s.2 bank
      change N_sweptRegionEntryBits.size s.2 ≤ width at widthKey
      change N_sweptRegionEntryBits.size s.1 ≤ width+NextAddress at widthAddress
      rw [optionBitEncoding_size_some,prodBitEncoding_size]
      omega
  have first := slotBits source.1.1 (fun s found => by
    obtain ⟨bank,reads⟩ := sweptRegionRetainedSources_atRight labels original store.2 s localRefs found
    exact ⟨Or.inl bank,reads⟩)
  have second := slotBits source.1.2 (fun s found => by
    obtain ⟨bank,reads⟩ := sweptRegionRetainedSources_atLeft labels original store.2 s localRefs found
    exact ⟨Or.inr bank,reads⟩)
  have vacuum : Slot.size source.1 ≤ 9*width+6*NextAddress+7 := by
    change (prodBitEncoding Maybe Maybe).size source.1 ≤ _
    rw [prodBitEncoding_size]
    omega
  refine ⟨?_,foldedRoster false,foldedRoster true⟩
  change Entry.size (.region (none,body,source.1,original,transported)) ≤ _
  rw [foldedOwnerRecipeEntryBits_size_region]
  change (prodBitEncoding Receipt (prodBitEncoding Body_sweptRegionEntryBits (prodBitEncoding Slot (prodBitEncoding Roster Roster)))).size
    (none,body,source.1,original,transported)+3 ≤ _
  rw [prodBitEncoding_size Receipt,prodBitEncoding_size Body_sweptRegionEntryBits,prodBitEncoding_size Slot,
    prodBitEncoding_size Roster,optionBitEncoding_size_none]
  dsimp only
  unfold sweptRegionOwnerEntryBitBound
  change Roster.size original ≤ foldedRegionVacuumRosterBitBound width count at before
  change Roster.size transported ≤ foldedRegionVacuumRosterBitBound width count at after
  omega

end SymPlGH.Record
