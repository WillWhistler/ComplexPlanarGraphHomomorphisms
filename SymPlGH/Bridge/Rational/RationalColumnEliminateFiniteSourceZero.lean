module

public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteFold

/-!
# Source-zero columns of finite rational elimination

Eliminating one pivot column changes no entry in a different column
where the source row is zero. This holds for any finite target word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core

variable {m n : ℕ}

/-- A source-zero column is unchanged in every row by the complete
finite target fold. -/
theorem rationalColumnEliminateFiniteFold_sourceZeroColumn
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (pivotColumn readColumn : Fin n)
    (source : Fin m)
    (targets : List (Fin m))
    (hzero : A source readColumn = 0) :
    ∀ row : Fin m,
      (rationalColumnEliminateFiniteFold
        A b pivotColumn source targets).matrix
          row readColumn = A row readColumn := by
  induction targets generalizing A b with
  | nil =>
      intro row
      rfl
  | cons target rest ih =>
      let updatedA := rationalAddRowMatrix A target source
        (-A target pivotColumn)
      let updatedB := rationalAddRowRHS b target source
        (-A target pivotColumn)
      have hunchanged (row : Fin m) :
          updatedA row readColumn = A row readColumn := by
        by_cases hrow : row = target
        · subst row
          simp [updatedA, rationalAddRowMatrix, hzero]
        · simp [updatedA, rationalAddRowMatrix, hrow]
      have hsource : updatedA source readColumn = 0 := by
        rw [hunchanged]
        exact hzero
      intro row
      exact (ih updatedA updatedB hsource row).trans
        (hunchanged row)

end SymPlGH.Bridge
