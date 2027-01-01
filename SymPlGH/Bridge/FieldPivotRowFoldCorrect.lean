module

public import SymPlGH.Statement.FieldPivotRowFoldProgram
public import SymPlGH.Core.ExactPivotReduction

/-!
# Physical stored-pivot reduction matches the compact algebraic kernel

The field-level compact basis uses `pivotReduce` with a designated
pivot coordinate for each retained row. The standard-TM2 row fold
stores the same finite rows as framed lists and the pivots as natural
indices. This module proves exact agreement of their remainders for
every finite row list, including zero pivots and the empty list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d n : ℕ} (P : Presentation d)

/-- One standard-TM2 cancellation has exactly the algebraic vector
effect at the designated finite pivot. -/
theorem Presentation.fieldStoredPivotCancel_ofFn
    (target source : Fin n → P.K)
    (pivot : Fin n) :
    P.fieldStoredPivotCancelProgram.run
        (List.ofFn target,
          (pivot.val, List.ofFn source)) =
      List.ofFn fun i =>
        target i - (target pivot / source pivot) * source i := by
  rw [P.fieldStoredPivotCancelProgram_run,
    P.fieldPivotCancelProgram_run]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hin : i < n := by
      simpa using hi
    simp [List.getElem_mapIdx, hin]

end SymPlGH.Bridge
