module

public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteFold
public import SymPlGH.Core.Rational.RationalRowTraceRank

/-!
# Rank invariant of a typed rational elimination suffix

Each target edit is an invertible row addition when its target
differs from the selected source. Hence the complete physical
suffix's semantic coefficient matrix has the input rank.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core

/-- A typed elimination list of distinct-from-source target rows
preserves the coefficient rank, regardless of its chosen multipliers. -/
theorem rationalColumnEliminateFiniteFold_rank
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (source : Fin m)
    (targets : List (Fin m))
    (hother : ∀ target ∈ targets, source ≠ target) :
    (rationalColumnEliminateFiniteFold A b column source
      targets).matrix.rank = A.rank := by
  induction targets generalizing A b with
  | nil => rfl
  | cons target rest ih =>
      have htarget : source ≠ target :=
        hother target (by simp)
      have hrest : ∀ next ∈ rest, source ≠ next := by
        intro next hnext
        exact hother next (by simp [hnext])
      change (rationalColumnEliminateFiniteFold
        (rationalAddRowMatrix A target source
          (-A target column))
        (rationalAddRowRHS b target source
          (-A target column)) column source rest).matrix.rank =
        A.rank
      exact (ih _ _ hrest).trans
        (rationalAddRow_rank A target source
          (-A target column) htarget)

/-- The finite suffix list printed from a framed augmented matrix
contains only rows distinct from its pivot source. -/
theorem rationalMatrixSuffixFinTargets_rank
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start : Fin m) :
    (rationalColumnEliminateFiniteFold A b column start
      (rationalMatrixSuffixFinTargets A b start)).matrix.rank =
      A.rank :=
  rationalColumnEliminateFiniteFold_rank A b column start
    (rationalMatrixSuffixFinTargets A b start)
    (rationalMatrixSuffixFinTargets_other A b start)

end SymPlGH.Bridge
