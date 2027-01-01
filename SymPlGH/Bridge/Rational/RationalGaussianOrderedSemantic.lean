module

public import SymPlGH.Bridge.Rational.RationalGaussianActiveZero
public import SymPlGH.Bridge.Rational.RationalPivotColumnEchelon

/-!
# Cleared coefficient prefixes through an ordered rational pivot

When the next coefficient column is processed, earlier zero columns
remain zero in the active suffix. The pivot column itself becomes
zero below the newly advanced rank.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured


/-- Every active row has zero in every coefficient column below the
given cutoff. -/
def RationalActivePrefixZero
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (rank cutoff : ℕ) : Prop :=
  ∀ column : Fin n, column.val < cutoff →
    RationalActiveColumnZero A rank column

/-- A successful normalized pivot and complete semantic suffix fold
extend the cleared prefix by the selected coefficient column. -/
theorem rationalSuccessfulColumn_activePrefixZero
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start pivot : Fin m)
    (hstart : start.val = rank)
    (hpivotActive : rank ≤ pivot.val)
    (hscan : rationalColumnPivotProgram.run
      ((column.val, start.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)) =
      pivot.val)
    (hprior : RationalActivePrefixZero A rank column.val) :
    let newA := rationalScaleRowMatrix
      (rationalSwapRowsMatrix A pivot start)
      start (A pivot column)⁻¹
    let newB := rationalScaleRowRHS
      (rationalSwapRowsRHS b pivot start)
      start (A pivot column)⁻¹
    let result := rationalColumnEliminateFiniteFold
      newA newB column start
      (rationalMatrixSuffixFinTargets newA newB start)
    RationalActivePrefixZero result.matrix
      (rank + 1) (column.val + 1) := by
  dsimp only
  let newA := rationalScaleRowMatrix
    (rationalSwapRowsMatrix A pivot start)
    start (A pivot column)⁻¹
  let newB := rationalScaleRowRHS
    (rationalSwapRowsRHS b pivot start)
    start (A pivot column)⁻¹
  let result := rationalColumnEliminateFiniteFold
    newA newB column start
    (rationalMatrixSuffixFinTargets newA newB start)
  have hunit : newA start column = 1 :=
    rationalColumnPivotNormalize_finite_unit
      A b column start pivot hscan
  have hcurrent : RationalActiveColumnZero
      result.matrix (rank + 1) column := by
    intro readRow hread
    have htarget : readRow ∈
        rationalMatrixSuffixFinTargets
          newA newB start :=
      rationalMatrixSuffixFinTargets_cover
        newA newB start readRow (by omega)
    exact (rationalMatrixSuffixFinite_echelon
      newA newB column start hunit).2 readRow htarget
  intro readColumn hread
  by_cases hprevious : readColumn.val < column.val
  · have hswap := rationalActiveColumnZero_swap
      A readColumn pivot start hpivotActive
        (by omega) (hprior readColumn hprevious)
    have hscaled := rationalActiveColumnZero_scale
      (rationalSwapRowsMatrix A pivot start)
      readColumn start (A pivot column)⁻¹ hswap
    have hfold := rationalActiveColumnZero_eliminationFold
      newA newB column readColumn start
        (by omega)
        (rationalMatrixSuffixFinTargets
          newA newB start) hscaled
    intro readRow hrow
    exact hfold readRow (by omega)
  · have heq : readColumn = column := Fin.ext (by omega)
    subst readColumn
    exact hcurrent

end SymPlGH.Bridge
