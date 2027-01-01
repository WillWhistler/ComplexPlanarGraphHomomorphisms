module

public import SymPlGH.Core.Rational.RationalEchelonFeasibility
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-!
# Rational square-matrix determinant and rank

The source-paid Gaussian machine computes rank. For a square rational
candidate minor, full rank is equivalent to a nonzero determinant.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- A square rational matrix has full rank exactly when its
determinant is nonzero. -/
theorem rationalSquare_rank_eq_iff_det_ne_zero
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    M.rank = n ↔ M.det ≠ 0 := by
  constructor
  · intro hrank
    have hlin : LinearIndependent ℚ M.row := by
      apply (linearIndependent_iff_card_eq_finrank_span).2
      simpa [Set.finrank, Matrix.rank_eq_finrank_span_row] using hrank.symm
    have hunit : IsUnit M :=
      Matrix.linearIndependent_row_iff_isUnit.mp hlin
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
  · intro hdet
    have hunit : IsUnit M :=
      (Matrix.isUnit_iff_isUnit_det M).mpr
        (isUnit_iff_ne_zero.mpr hdet)
    have hlin : LinearIndependent ℚ M.row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr hunit
    simpa using hlin.rank_matrix

end SymPlGH.Core
