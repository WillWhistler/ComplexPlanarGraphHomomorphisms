module

public import SymPlGH.Problem.ArchivedHostSlotOwnership
public import SymPlGH.Problem.RecursiveHostArchive

/-!
# Charge the expanded host instructions by their original rows

The archive visit includes each paid owner at most once. Its
local charge counts only that owner's original slots and strips.
The words stored at those addresses remain compressed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.SavedHostTree

variable {storage : HostOccurrenceStorage} {archive : SelectedHostArchive}
  (earlier : archive.PredecessorsRead) (placed : SavedHostSlotPlacements storage archive)

private theorem sum_map_flatMap {α β : Type} (rows : List α) (expand : α → List β) (size : β → ℕ) :
    ((rows.flatMap expand).map size).sum = (rows.map (fun row => ((expand row).map size).sum)).sum := by
  induction rows with
  | nil => rfl
  | cons row rest
      prior => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, prior]

end SymPlGH.Record.SavedHostTree
