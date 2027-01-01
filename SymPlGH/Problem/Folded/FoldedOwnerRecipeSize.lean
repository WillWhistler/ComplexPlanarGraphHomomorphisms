module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeRead

/-!
# Charge the appended folded recipe and source row
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

private abbrev Input := foldedOwnerRecipeInputBits
abbrev FoldedOwnerRecipeSize.SourceRow := listBitEncoding foldedVacuumSourceBits
open FoldedOwnerRecipeSize
abbrev FoldedOwnerRecipeSize.Store := foldedOwnerRecipeStoreBits
private abbrev Row := foldedOwnerRecipeEntryBits

/-- Appending one entry to a list increases its encoded size by twice the entry's size plus two. -/
theorem listBitEncoding_append_singleton_charge {A : Type} (bits : BitEncoding A)
    (earlier : List A) (row : A) :
    (listBitEncoding bits).size (earlier ++ [row]) = (listBitEncoding bits).size earlier + 2*(bits.size row+1) := by
  have charge := listBitEncoding_size_append bits earlier [row]
  simp only [listBitEncoding_size,listEncodingTokenCount] at charge
  simp only [listBitEncoding_size]
  omega

/-- The source append pays one ordered list of earlier references, if used. -/
theorem foldedRetainedSourceProgram_charge (charge : Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) :
    foldedOwnerSourceArchiveBits.size (foldedRetainedSourceProgram.run ((charge,rows),archive)).2 ≤
      foldedOwnerSourceArchiveBits.size archive + 2*(SourceRow.size rows+1) := by
  rw [foldedRetainedSourceProgram_run]
  cases charge with
  | none => exact Nat.le_add_right ..
  | some label =>
    rcases rows with _ | ⟨first,_ | ⟨next,rest⟩⟩
    · exact Nat.le_add_right ..
    · exact Nat.le_add_right ..
    · exact (listBitEncoding_append_singleton_charge SourceRow archive (first::next::rest)).le

/-- Old coefficient records keep their encodings. The bit growth
is charged to the one written row and, on a gather, its ordered
source references. Coefficient handles stay addresses. -/
theorem appendFoldedOwnerRecipe_charge (receipt : CheckerboardReplayOpenFoldReceipt)
    (store : FoldedOwnerRecipeStore) (body : RationalBodyGraftInput × List BodyEdit)
    (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ) :
    let opposite := original.filter (fun row => row.2.2.1 != receipt.2.1)
    let selected := if receipt.2.1 then labels.2 else labels.1
    let source := foldedRetainedSourceProgram.run ((selected,opposite),store.2)
    let slot := if receipt.2.1 then (none,source.1) else (source.1,none)
    let row : FoldedOwnerRecipeRow := (receipt,body,handles,slot,opposite,transported)
    (Store).size (appendFoldedOwnerRecipe receipt store body handles original transported labels) ≤
      (Store).size store + 4*(foldedOwnerRecipeRowBits.size row+3) + 2*(SourceRow.size opposite+1) := by
  intro opposite selected source slot row
  have archive : foldedOwnerRecipeArchiveBits.size (store.1 ++ [.folded row]) =
      foldedOwnerRecipeArchiveBits.size store.1 + 2*(Row.size (.folded row)+1) :=
    listBitEncoding_append_singleton_charge Row store.1 (.folded row)
  have payment := foldedRetainedSourceProgram_charge selected opposite store.2
  change (Store).size (store.1 ++ [.folded row],source.2) ≤ _
  simp only [Store,foldedOwnerRecipeStoreBits,prodBitEncoding_size,archive,Row,foldedOwnerRecipeEntryBits_size_folded]
  change foldedOwnerSourceArchiveBits.size source.2 ≤ _ at payment
  omega

end SymPlGH.Record
