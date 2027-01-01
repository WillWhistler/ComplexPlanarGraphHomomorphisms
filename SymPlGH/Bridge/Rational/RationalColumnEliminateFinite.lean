module

public import SymPlGH.Bridge.Rational.RationalAugmentedMatrixRowPrograms
public import SymPlGH.Complexity.Structured.RationalColumnEliminateRowProgram

/-!
# Finite-system meaning of a source-paid column elimination

On an aligned augmented rational matrix, the physical target-entry
read computes the semantic coefficient. One printed elimination pass
is the corresponding elementary row addition and preserves the full
inhomogeneous solution set when its source and target differ.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {m n : ℕ}

/-- The entry of an aligned augmented row list at a target row and column is the matrix entry
    there. -/
theorem rationalAugmentedList_target_entry
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (target : Fin m) (column : Fin n) :
    rationalRowCoordinate
      ((List.ofFn (fun row : Fin m => List.ofFn
        (rationalAugmentedMatrix A b row)))[target.val]?.getD [])
      column.val =
      A target column := by
  have hcolumn : column.val < n + 1 := by omega
  simp only [rationalRowCoordinate,
    List.getElem?_ofFn, dite_eq_left target.isLt,
    dite_eq_left hcolumn, Option.getD_some]
  simp [rationalAugmentedMatrix]

/-- The costed target-row elimination prints the augmented matrix of
the exact semantic row addition with scalar `-A target column`. -/
theorem rationalColumnEliminateRowProgram_augmented
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (source target : Fin m) :
    rationalColumnEliminateRowProgram.run
        (((column.val, source.val), target.val),
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          (rationalAddRowMatrix A target source
            (-A target column))
          (rationalAddRowRHS b target source
            (-A target column)) row) := by
  rw [rationalColumnEliminateRowProgram_run,
    rationalAugmentedList_target_entry]
  exact rationalMatrixAddRowProgram_augmented
    A b target source (-A target column)

end SymPlGH.Bridge
