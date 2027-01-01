module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryOuterCap
public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteFold
public import SymPlGH.Complexity.Structured.RationalMatrixColumnSourceProgram
public import SymPlGH.Bridge.Rational.RationalColumnPivotFinite
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnProgram
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnStepProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
/-!
# Finite-system semantics for the fixed history column machine

The physical pivot-history bound uses one chosen pair of column-cap
constants. Here that same pair is connected to the typed augmented
row operations, so solution-set preservation and bit growth refer to
the same printed program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The fixed history cap prints the typed suffix elimination of an
aligned augmented rational system. -/
theorem rationalHistoryColumnCap_augmented
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start : Fin m) :
    ((rationalMatrixSuffixEliminationFromSourceProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((column.val, start.val),
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row))).2 =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          (rationalColumnEliminateFiniteFold A b column start
            (rationalMatrixSuffixFinTargets A b start)).matrix
          (rationalColumnEliminateFiniteFold A b column start
            (rationalMatrixSuffixFinTargets A b start)).rhs row) := by
  let rows := List.ofFn fun row : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b row)
  have hstart : start.val < rows.length := by
    simp [rows]
  have hcolumn : ∀ target ∈
      rationalMatrixSuffixTargetsProgram.run
        (start.val, rows),
      column.val < (rows[target]?.getD []).length := by
    intro target htarget
    have htargetRange :=
      (rationalMatrixSuffixTargetsProgram_mem_bounds
        start.val rows target htarget).2
    rw [List.getElem?_eq_getElem htargetRange]
    simp [rows]
  rw [rationalHistoryColumnCap_exact
    column.val start.val rows hstart hcolumn]
  rw [← rationalMatrixSuffixFinTargets_values A b start]
  exact rationalMatrixEliminationFold_augmented A b column
    start (rationalMatrixSuffixFinTargets A b start)

end SymPlGH.Bridge
