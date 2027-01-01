module

public import SymPlGH.Bridge.Rational.RationalGaussianOrderedSemantic

/-!
# Past rows of a rational pivot step

A pivot at the active row edits only that row and rows strictly
after it. This local fact supports the triangular invariant of an
ordered inverse-tableau sweep.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {m n : ℕ}

/-- A successful pivot leaves every row strictly before the active
rank unchanged, in every coefficient column. -/
theorem rationalSuccessfulColumn_pastRows
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start pivot : Fin m)
    (hpivot : start.val ≤ pivot.val)
    (row : Fin m) (hrow : row.val < start.val)
    (readColumn : Fin n) :
    let newA := rationalScaleRowMatrix
      (rationalSwapRowsMatrix A pivot start)
      start (A pivot column)⁻¹
    let newB := rationalScaleRowRHS
      (rationalSwapRowsRHS b pivot start)
      start (A pivot column)⁻¹
    (rationalColumnEliminateFiniteFold
      newA newB column start
      (rationalMatrixSuffixFinTargets newA newB start)).matrix
        row readColumn = A row readColumn := by
  dsimp only
  let newA := rationalScaleRowMatrix
    (rationalSwapRowsMatrix A pivot start)
    start (A pivot column)⁻¹
  let newB := rationalScaleRowRHS
    (rationalSwapRowsRHS b pivot start)
    start (A pivot column)⁻¹
  have htargets :
      ∀ target ∈ rationalMatrixSuffixFinTargets
          newA newB start,
        target ≠ row := by
    intro target htarget heq
    subst target
    have hvalue : row.val ∈
        rationalMatrixSuffixTargetsProgram.run
          (start.val,
            List.ofFn fun sourceRow : Fin m =>
              List.ofFn
                (rationalAugmentedMatrix
                  newA newB sourceRow)) := by
      rw [← rationalMatrixSuffixFinTargets_values]
      exact List.mem_map.mpr ⟨row, htarget, rfl⟩
    have hafter :=
      (rationalMatrixSuffixTargetsProgram_mem_bounds
        start.val _ row.val hvalue).1
    omega
  have hfold := rationalColumnEliminateFiniteFold_other_row
    newA newB column start row
    (rationalMatrixSuffixFinTargets newA newB start)
    htargets readColumn
  have hneStart : row ≠ start := by
    intro heq
    subst row
    omega
  have hnePivot : row ≠ pivot := by
    intro heq
    subst row
    omega
  have hswap :
      rationalSwapRowsMatrix A pivot start row readColumn =
        A row readColumn := by
    simp [rationalSwapRowsMatrix,
      Equiv.swap_apply_of_ne_of_ne, hnePivot, hneStart]
  simpa only [newA, rationalScaleRowMatrix, ite_eq_right hneStart,
    hswap] using hfold

/-- A normalized pivot row stays zero in every earlier cleared
column, including after the complete suffix elimination. -/
theorem rationalSuccessfulColumn_pivotPriorZero
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start pivot : Fin m)
    (hpivot : start.val ≤ pivot.val)
    (hprior : RationalActivePrefixZero
      A start.val column.val)
    (readColumn : Fin n)
    (hread : readColumn.val < column.val) :
    let newA := rationalScaleRowMatrix
      (rationalSwapRowsMatrix A pivot start)
      start (A pivot column)⁻¹
    let newB := rationalScaleRowRHS
      (rationalSwapRowsRHS b pivot start)
      start (A pivot column)⁻¹
    (rationalColumnEliminateFiniteFold
      newA newB column start
      (rationalMatrixSuffixFinTargets newA newB start)).matrix
        start readColumn = 0 := by
  dsimp only
  let newA := rationalScaleRowMatrix
    (rationalSwapRowsMatrix A pivot start)
    start (A pivot column)⁻¹
  let newB := rationalScaleRowRHS
    (rationalSwapRowsRHS b pivot start)
    start (A pivot column)⁻¹
  have hswap := rationalActiveColumnZero_swap
    A readColumn pivot start hpivot le_rfl
      (hprior readColumn hread)
  have hscaled := rationalActiveColumnZero_scale
    (rationalSwapRowsMatrix A pivot start)
    readColumn start (A pivot column)⁻¹ hswap
  have hfold := rationalActiveColumnZero_eliminationFold
    newA newB column readColumn start le_rfl
      (rationalMatrixSuffixFinTargets newA newB start)
      hscaled
  exact hfold start le_rfl

end SymPlGH.Bridge
