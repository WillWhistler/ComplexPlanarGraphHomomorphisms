module

public import SymPlGH.Problem.RegionOwnerPersistentWrite
public import SymPlGH.Problem.Folded.FoldedLiveWindowCounted

/-!
# Count the literal region entry and retained source row

A local budget reads the genuine receipt, the sealed body and the
two vacuum rosters. Both the inherited address and a newly allocated
source address fit the width of the previous source archive.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner

abbrev N_regionOwnerEntryBits := natBitEncoding
private abbrev Receipt := checkerboardReplayOpenFoldReceiptBits
private abbrev Body := foldedRegionRecipeBodyBits
private abbrev Slot := foldedOwnerVacuumRowBits
private abbrev Maybe := optionBitEncoding (prodBitEncoding N_regionOwnerEntryBits N_regionOwnerEntryBits)
abbrev RegionOwnerEntryBits.Source := foldedVacuumSourceBits
open RegionOwnerEntryBits
abbrev RegionOwnerEntryBits.Roster := listBitEncoding Source
abbrev RegionOwnerEntryBits.Entry := foldedOwnerRecipeEntryBits

/-- The occupied rosters in a measured fold use earlier source
addresses and bounded local site and bank labels. -/
structure FoldedRegionRostersFit (width count : ℕ) (archive : FoldedOwnerSourceArchive)
    (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ) : Prop where
  archiveWidth : N_regionOwnerEntryBits.size archive.length ≤ width
  originalCount : original.length ≤ count
  transportedCount : transported.length ≤ count
  earlier : ∀ row ∈ original ++ transported, row.2.1 < archive.length
  tags : ∀ row ∈ original ++ transported,
    N_regionOwnerEntryBits.size row.1 ≤ width ∧ (optionBitEncoding N_regionOwnerEntryBits).size row.2.2.2 ≤ width+1
  selected : ∀ i, labels.1 = some i ∨ labels.2 = some i → N_regionOwnerEntryBits.size i ≤ width

/-- One list frame per occupied site and one closing delimiter. -/
def foldedRegionVacuumRosterBitBound (width count : ℕ) : ℕ :=
  2 * (count * (5*width+7) + 1)

/-- Any list of at most `count` original or transported rows has roster size within the region
    vacuum roster bit bound. -/
theorem FoldedRegionRostersFit.listBits_le {width count : ℕ} {archive : FoldedOwnerSourceArchive}
    {original transported : List FoldedVacuumSource} {labels : Option ℕ × Option ℕ}
    (rosters : FoldedRegionRostersFit width count archive original transported labels)
    (rows : List FoldedVacuumSource) (length : rows.length ≤ count)
    (members : ∀ row ∈ rows, row ∈ original ++ transported) :
    Roster.size rows ≤ foldedRegionVacuumRosterBitBound width count := by
  have rowBits (row : FoldedVacuumSource) (here : row ∈ rows) : Source.size row ≤ 5*width+6 := by
    have sourceWidth : N_regionOwnerEntryBits.size row.2.1 ≤ width :=
      (natBitEncoding_size_mono (rosters.earlier row (members row here)).le).trans rosters.archiveWidth
    obtain ⟨site,key⟩ := rosters.tags row (members row here)
    change (optionBitEncoding natBitEncoding).size row.2.2.2 ≤ width+1 at key
    change (prodBitEncoding N_regionOwnerEntryBits (prodBitEncoding N_regionOwnerEntryBits CurrentBanks.printedSlotBits)).size row ≤ _
    simp only [CurrentBanks.printedSlotBits,prodBitEncoding_size,boolBitEncoding_size]
    omega
  apply (listBitEncoding_size_le Source rows (5*width+6) rowBits).trans
  unfold foldedRegionVacuumRosterBitBound
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right (5*width+7) length) _)

/-- The bit size of a region recipe entry is the size of its row plus 3. -/
theorem foldedOwnerRecipeEntryBits_size_region (row : FoldedRegionOwnerRecipeRow) :
    Entry.size (.region row) = foldedRegionOwnerRecipeRowBits.size row + 3 := by
  change (sumBitEncoding N_regionOwnerEntryBits foldedOwnerRecipeBodyEntryBits).size (.inr (.inr (.inl row))) = _
  rw [sumBitEncoding_size_inr,sumBitEncoding_size_inr,sumBitEncoding_size_inl]

end SymPlGH.Record
