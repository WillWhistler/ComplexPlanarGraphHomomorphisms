module

public import SymPlGH.Problem.PersistentFoldedSubdivisionCoefficients
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeEarlierRefs

/-!
# Charge the auxiliary cup append

Auxiliary recipes are leaves. The coefficient and cup archives pay
for their new frames, and existing source references keep their order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

abbrev N_persistentFoldedSubdivisionCharge := natBitEncoding
abbrev PersistentFoldedSubdivisionCharge.Cup := optionBitEncoding foldedSubdivisionCupWordsBits
open PersistentFoldedSubdivisionCharge
abbrev PersistentFoldedSubdivisionCharge.Catalogue := prodBitEncoding N_persistentFoldedSubdivisionCharge (listBitEncoding Cup)
private abbrev Leaf := foldedOwnerRecipeEntryBits
abbrev PersistentFoldedSubdivisionCharge.Store := foldedOwnerRecipeStoreBits

private theorem listAppend_charge {A : Type} (bits : BitEncoding A)
    (old rows : List A) (width : ℕ) (counted : ∀ row ∈ rows, bits.size row ≤ width) :
    (listBitEncoding bits).size (old ++ rows) ≤
      (listBitEncoding bits).size old + 2*(rows.length*(width+1)) := by
  have length := listBitEncoding_size_append bits old rows
  have fresh := listBitEncoding_size_le bits rows width counted
  omega

/-- Auxiliary leaves preserve the strict earlier-reference law
of both archives before the folded recipe is appended. -/
theorem persistentFoldedSubdivisionCoefficientIndexProgram_earlierReferences
    (prior : FoldedSubdivisionCoefficientIndex) (input : FoldedSubdivisionWordInput)
    (earlier : prior.1.1.HasEarlierReferences) :
    (persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,input)).1.1.HasEarlierReferences := by
  rw [persistentFoldedSubdivisionCoefficientIndexProgram_run]
  refine ⟨?_,earlier.2⟩
  intro i row found
  let rows := foldedSubdivisionWordRowsProgram.run input
  let cups := rows.1 ++ rows.2
  change (prior.1.1.1 ++ cups.mapIdx (fun j _ => .inl (prior.2.1+prior.2.2.length+j)))[i]? = some row at found
  by_cases old : i < prior.1.1.1.length
  · rw [List.getElem?_append_left old] at found
    exact earlier.1 i row found
  · rw [List.getElem?_append_right (Nat.le_of_not_gt old),List.getElem?_mapIdx] at found
    cases seen : cups[i-prior.1.1.1.length]? with
    | none => simp only [seen,Option.map_none,reduceCtorEq] at found
    | some cup =>
      rw [seen,Option.map_some] at found
      obtain rfl := Option.some.inj found
      trivial

/-- The coefficient archive pays for one framed leaf key per
printed cup. The largest fresh key bounds their binary widths. -/
theorem persistentFoldedSubdivisionCoefficientIndexProgram_archiveCharge
    (prior : FoldedSubdivisionCoefficientIndex) (input : FoldedSubdivisionWordInput) (width : ℕ)
    (bounded : let rows := foldedSubdivisionWordRowsProgram.run input
      N_persistentFoldedSubdivisionCharge.size (prior.2.1+prior.2.2.length+(rows.1++rows.2).length) ≤ width) :
    let rows := foldedSubdivisionWordRowsProgram.run input
    let cups := rows.1 ++ rows.2
    Store.size (persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,input)).1.1 ≤
      Store.size prior.1.1 + 4*(cups.length*(width+2)) := by
  intro rows cups
  let fresh := prior.2.1+prior.2.2.length
  let keys : List (FoldedOwnerRecipeEntry) := cups.mapIdx (fun i _ => Sum.inl (fresh+i))
  have keySize (row : FoldedOwnerRecipeEntry) (found : row ∈ keys) : Leaf.size row ≤ width+1 := by
    obtain ⟨i,read⟩ := List.mem_iff_get.mp found
    have length : keys.length = cups.length := List.length_mapIdx
    have inside : i.val ≤ cups.length := i.isLt.le.trans length.le
    have paid : N_persistentFoldedSubdivisionCharge.size (fresh+i.val) ≤ width := (natBitEncoding_size_mono (Nat.add_le_add_left inside _)).trans bounded
    rw [← read]
    change Leaf.size ((cups.mapIdx (fun j _ => Sum.inl (β := FoldedOwnerRecipeBodyEntry) (fresh+j))).get i) ≤ _
    rw [List.get_eq_getElem,List.getElem_mapIdx,sumBitEncoding_size_inl]
    exact Nat.add_le_add_right paid 1
  have appended := listAppend_charge Leaf prior.1.1.1 keys (width+1) keySize
  have length : keys.length = cups.length := List.length_mapIdx
  rw [length] at appended
  rw [persistentFoldedSubdivisionCoefficientIndexProgram_run]
  change (prodBitEncoding (listBitEncoding Leaf) foldedOwnerSourceArchiveBits).size
      (prior.1.1.1++keys,prior.1.1.2) ≤
    (prodBitEncoding (listBitEncoding Leaf) foldedOwnerSourceArchiveBits).size prior.1.1 +
      4*(cups.length*(width+2))
  rw [prodBitEncoding_size,prodBitEncoding_size]
  change 2*(listBitEncoding Leaf).size (prior.1.1.1++keys)+1+foldedOwnerSourceArchiveBits.size prior.1.1.2 ≤
    2*(listBitEncoding Leaf).size prior.1.1.1+1+foldedOwnerSourceArchiveBits.size prior.1.1.2 +
      4*(cups.length*(width+2))
  change (listBitEncoding Leaf).size (prior.1.1.1++keys) ≤
    (listBitEncoding Leaf).size prior.1.1.1 + 2*(cups.length*(width+2)) at appended
  omega

/-- The persistent cup directory pays for its new signed address
pairs at the width of their actual retained tape addresses. -/
theorem persistentFoldedSubdivisionCoefficientIndexProgram_catalogueCharge
    (prior : FoldedSubdivisionCoefficientIndex) (input : FoldedSubdivisionWordInput) (width : ℕ)
    (bounded : let rows := foldedSubdivisionWordRowsProgram.run input
      ∀ pair, some pair ∈ rows.1++rows.2 → N_persistentFoldedSubdivisionCharge.size pair.1 ≤ width ∧ N_persistentFoldedSubdivisionCharge.size pair.2 ≤ width) :
    let rows := foldedSubdivisionWordRowsProgram.run input
    let cups := rows.1 ++ rows.2
    Catalogue.size (persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,input)).2 ≤
      Catalogue.size prior.2 + 2*(cups.length*(3*width+3)) := by
  intro rows cups
  have rowSize (row : Option FoldedSubdivisionCupWords) (found : row ∈ cups) : Cup.size row ≤ 3*width+2 := by
    cases row with
    | none => rw [optionBitEncoding_size_none]; omega
    | some pair =>
      obtain ⟨first,second⟩ := bounded pair found
      change (optionBitEncoding (prodBitEncoding N_persistentFoldedSubdivisionCharge N_persistentFoldedSubdivisionCharge)).size (some pair) ≤ _
      rw [optionBitEncoding_size_some,prodBitEncoding_size]
      omega
  have appended := listAppend_charge Cup prior.2.2 cups (3*width+2) rowSize
  rw [persistentFoldedSubdivisionCoefficientIndexProgram_run]
  change Catalogue.size (prior.2.1,prior.2.2++cups) ≤ Catalogue.size prior.2 + _
  rw [Catalogue,prodBitEncoding_size,prodBitEncoding_size]
  change 2*N_persistentFoldedSubdivisionCharge.size prior.2.1+1+(listBitEncoding Cup).size (prior.2.2++cups) ≤
    2*N_persistentFoldedSubdivisionCharge.size prior.2.1+1+(listBitEncoding Cup).size prior.2.2+2*(cups.length*(3*width+3))
  change (listBitEncoding Cup).size (prior.2.2++cups) ≤
    (listBitEncoding Cup).size prior.2.2+2*(cups.length*(3*width+3)) at appended
  omega

end SymPlGH.Record
