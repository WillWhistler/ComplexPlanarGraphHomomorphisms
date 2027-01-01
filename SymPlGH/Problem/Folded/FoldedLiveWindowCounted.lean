module

public import SymPlGH.Problem.Folded.FoldedLiveWindowPrepare
public import SymPlGH.Problem.Live.LiveFoldedCoefficientAppend
public import SymPlGH.Problem.Live.LiveFoldedReplayLoad

/-!
# Count the writes of the measured live owner update

The owner append and the cup catalogue extend the same entering
archives. The live directories have one additional stable address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

private abbrev N := natBitEncoding

/-- A retained slot keeps one earlier source or gets the newly
appended source row. Its label is precisely the selected bank key. -/
theorem foldedRetainedSourceProgram_readsAddress (selected : Option ℕ)
    (rows : List FoldedVacuumSource) (prior : FoldedOwnerSourceArchive) (slot : ℕ × ℕ)
    (earlier : ∀ row ∈ rows, row.2.1 < prior.length)
    (read : (foldedRetainedSourceProgram.run ((selected,rows),prior)).1 = some slot) :
    let next := (foldedRetainedSourceProgram.run ((selected,rows),prior)).2
    selected = some slot.2 ∧ ∃ value, next[slot.1]? = some value := by
  rw [foldedRetainedSourceProgram_run] at read ⊢
  rcases selected with _ | label
  · cases rows <;> simp at read
  · rcases rows with _ | ⟨first,_ | ⟨second,rest⟩⟩
    · cases read
    · have named : (first.2.1,label) = slot := Option.some.inj read
      subst slot
      have before := earlier first (List.mem_cons_self ..)
      exact ⟨rfl,prior[first.2.1],List.getElem?_eq_getElem before⟩
    · have named : (prior.length,label) = slot := Option.some.inj read
      subst slot
      exact ⟨rfl,first::second::rest,by simp⟩

end SymPlGH.Record
