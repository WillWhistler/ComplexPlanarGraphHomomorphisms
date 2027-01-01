module

public import SymPlGH.Problem.Checkerboard.CheckerboardFoldedOwnerRecipe

/-!
# Read the fresh folded owner and its original source addresses

Each transition appends one recipe row. Additional source rows occur
only when more than one original occupant feeds the retained slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

/-- The new address is the prior coefficient archive length. Its
references and cap list are exactly those used by the measured fold. -/
theorem appendFoldedOwnerRecipe_atIndex (receipt : CheckerboardReplayOpenFoldReceipt)
    (store : FoldedOwnerRecipeStore) (body : RationalBodyGraftInput × List BodyEdit)
    (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ) :
    let provenance := original.filter (fun row => row.2.2.1 != receipt.2.1)
    let selected := if receipt.2.1 then labels.2 else labels.1
    let source := foldedRetainedSourceProgram.run ((selected,provenance),store.2)
    let slot := if receipt.2.1 then (none,source.1) else (source.1,none)
    let next := appendFoldedOwnerRecipe receipt store body handles original transported labels
    store.1 <+: next.1 ∧ next.1.length = store.1.length + 1 ∧
    next.1[store.1.length]? = some (.folded (receipt,body,handles,slot,provenance,transported)) := by
  intro provenance selected source slot next
  let row : FoldedOwnerRecipeEntry := .folded (receipt,body,handles,slot,provenance,transported)
  change store.1 <+: (store.1 ++ [row]) ∧
    (store.1 ++ [row]).length = store.1.length + 1 ∧
    (store.1 ++ [row])[store.1.length]? = some row
  exact ⟨List.prefix_append _ _,by simp,by simp⟩

/-- The retained source program extends the source archive by at most one entry, keeping the old
    archive as a prefix. -/
theorem foldedRetainedSourceProgram_sourceCount (selected : Option ℕ)
    (names : List FoldedVacuumSource) (source : FoldedOwnerSourceArchive) :
    let next := (foldedRetainedSourceProgram.run ((selected,names),source)).2
    source <+: next ∧ next.length ≤ source.length + 1 := by
  rw [foldedRetainedSourceProgram_run]
  cases selected <;> rcases names with _ | ⟨first,_ | ⟨last,tail⟩⟩ <;> simp

/-- Appending a folded owner recipe increases the source count by one. -/
theorem appendFoldedOwnerRecipe_sourceCount (receipt : CheckerboardReplayOpenFoldReceipt)
    (store : FoldedOwnerRecipeStore) (body : RationalBodyGraftInput × List BodyEdit)
    (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ) :
    let next := appendFoldedOwnerRecipe receipt store body handles original transported labels
    store.2 <+: next.2 ∧ next.2.length ≤ store.2.length + 1 := by
  exact foldedRetainedSourceProgram_sourceCount _ _ store.2

end SymPlGH.Record
