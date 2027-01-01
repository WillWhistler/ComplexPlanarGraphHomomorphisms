module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairScheduleFold

/-!
# Pure terminal relabeling after physical identifications

The physical shrinking fold stops at the right width. A finite
bijection can remain on those wires. These definitions isolate its
pure table action and show that the full abstract identification
schedule is exactly the shrinking table followed by that terminal
permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement

variable {F : Type} {d : ℕ}

/-- The final bijection after all width-decreasing steps, including
the empty-width identity. -/
def DiagonalIdentificationSchedule.terminalPermutation
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    Equiv.Perm (Fin target) :=
  match schedule with
  | .done _ => Equiv.refl _
  | .relabel _ permutation => permutation
  | .step _ tail => tail.terminalPermutation

/-- Pure diagonal identifications before the final bijection. -/
def DiagonalIdentificationSchedule.applyStepTable
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F) :
    (Fin target → Domain d) → F :=
  match schedule with
  | .done _ => table
  | .relabel _ _ => table
  | .step permutation tail =>
      tail.applyStepTable
        (fun assignment => table
          ((Fin.snoc assignment
            (assignment (Fin.last _))) ∘ permutation))

/-- The abstract full schedule is the decreasing-width pullback
followed by its one remaining same-width relabeling. -/
theorem DiagonalIdentificationSchedule.applyTable_eq_step_terminal
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F) :
    schedule.applyTable table =
      fun assignment => schedule.applyStepTable table
        (assignment ∘ schedule.terminalPermutation) := by
  induction schedule with
  | done width => rfl
  | relabel n permutation => rfl
  | step permutation tail ih =>
      exact ih (fun assignment => table
        ((Fin.snoc assignment
          (assignment (Fin.last _))) ∘ permutation))

end SymPlGH.Bridge
