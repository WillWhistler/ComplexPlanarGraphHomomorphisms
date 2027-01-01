module

public import SymPlGH.Complexity.Structured.RationalAugmentedRowsProgram
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows

/-!
# Finite exactness of source-paid augmented rows

The TM2 row printer appends each RHS entry in the final column of
the corresponding finite matrix row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

private theorem zip_ofFn {α β : Type} {m : ℕ}
    (first : Fin m → α) (second : Fin m → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn fun row : Fin m => (first row, second row) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_zip]

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- The costed augmented-row printer emits the exact finite
augmented matrix in row order. -/
theorem rationalAugmentedRowsProgram_finite :
    rationalAugmentedRowsProgram.run
      ((List.ofFn fun row : Fin m =>
          List.ofFn fun column : Fin n => A row column),
        List.ofFn b) =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row) := by
  rw [rationalAugmentedRowsProgram_run_eq_zip]
  · rw [zip_ofFn, List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext row
    change (List.ofFn fun column : Fin n => A row column) ++ [b row] =
      List.ofFn (rationalAugmentedMatrix A b row)
    rw [List.ofFn_succ']
    simp
  · simp

end SymPlGH.Bridge
