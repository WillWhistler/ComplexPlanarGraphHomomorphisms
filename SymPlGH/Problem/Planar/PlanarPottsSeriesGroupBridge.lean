module

public import SymPlGH.Problem.Planar.PlanarPottsSeriesOutputPairing

/-!
# Grouped all-edge writer and same-site iteration

The public all-edge writer processes `k` copies of one original edge
representative before moving to the next representative. This module
identifies each such list segment with the checked same-site iterator.
The bridge makes the final same-site pairing table available to the
all-edge fold without equating different edge groups.
-/

@[expose] public section

namespace SymPlGH.Problem

namespace OriginalSeriesState

/-- Mark the current numeric copy of an original dart as the active
site for a same-dart series run. -/
def marked {n : ℕ} (state : OriginalSeriesState n)
    (site : Fin n) : MarkedSeriesInput :=
  ⟨state.input, state.oldDart site⟩

/-- A step at a site steps its mark. -/
@[simp] theorem step_marked {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).marked site = (state.marked site).step := rfl

/-- The public list writer executes the first site list before the
second. -/
theorem run_append {n : ℕ} (state : OriginalSeriesState n)
    (first second : List (Fin n)) :
    run (first ++ second) state =
      run second (run first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons site rest ih =>
    simpa only [List.cons_append, run_cons] using
      ih (state.step site)

/-- The retained copy of an original dart is injectively numbered. -/
theorem oldDart_injective {n : ℕ}
    (state : OriginalSeriesState n) :
    Function.Injective state.oldDart := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa only [state.oldDart_val] using hval

end OriginalSeriesState

end SymPlGH.Problem
