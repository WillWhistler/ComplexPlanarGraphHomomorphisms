module

public import SymPlGH.Core.SelectedFiniteBorderedMinorIdentity
public import SymPlGH.Bridge.Rational.RationalPhysicalPivotRowLabels

/-!
# Pivot-minor history for a physical rational matrix

The history stores selected source rows and columns, a labelling of
physical row positions by original rows, and the exact active-row
coordinate formula. Inactive rows may retain previously normalized
entries; the cost proof tracks their size separately. This record
does not assert a branch decision for the Gaussian pivot scan.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- A pivot-minor history: the rows are obtained from the source by Gaussian pivots of the given
    rank. -/
structure RationalPivotMinorHistory
    {m w : ℕ} (source : Matrix (Fin m) (Fin w) ℚ)
    (rank : ℕ) (rows : List (List ℚ)) where
  rowCount : rows.length = m
  rowWidth : ∀ row : Fin m,
    (rows[row.val]?.getD []).length = w
  rowLabel : Fin m ≃ Fin m
  pivotRows : Fin rank → Fin m
  pivotColumns : Fin rank → Fin w
  prefixNonzero :
    (source.submatrix pivotRows pivotColumns).det ≠ 0
  activeEntry : ∀ row : Fin m, rank ≤ row.val →
    ∀ column : Fin w,
      rationalRowCoordinate
        (rows[row.val]?.getD []) column.val =
        (source.submatrix
          (rationalSelectOne pivotRows (rowLabel row))
          (rationalSelectOne pivotColumns column)).det /
          (source.submatrix pivotRows pivotColumns).det

/-- Before the first pivot, the physical source word has the
order-zero minor history with the identity row labelling. -/
def rationalPivotMinorHistoryInitial
    {m w : ℕ} (source : Matrix (Fin m) (Fin w) ℚ) :
    RationalPivotMinorHistory source 0
      (List.ofFn fun row : Fin m => List.ofFn (source row)) := by
  refine {
    rowCount := by simp
    rowWidth := ?_
    rowLabel := Equiv.refl (Fin m)
    pivotRows := Fin.elim0
    pivotColumns := Fin.elim0
    prefixNonzero := ?_
    activeEntry := ?_ }
  · intro row
    simp
  · simp only [Matrix.det_fin_zero]
    exact one_ne_zero
  · intro row _ column
    have hrow :
        rationalSelectOne (Fin.elim0 : Fin 0 → Fin m)
          row (0 : Fin 1) = row := by
      rw [rationalSelectOne_eq_append]
      exact Fin.append_right
        (Fin.elim0 : Fin 0 → Fin m)
        (fun _ : Fin 1 => row) (0 : Fin 1)
    have hcolumn :
        rationalSelectOne (Fin.elim0 : Fin 0 → Fin w)
          column (0 : Fin 1) = column := by
      rw [rationalSelectOne_eq_append]
      exact Fin.append_right
        (Fin.elim0 : Fin 0 → Fin w)
        (fun _ : Fin 1 => column) (0 : Fin 1)
    rw [Matrix.det_fin_zero]
    simp [rationalRowCoordinate,
      hrow, hcolumn]

/-- Swapping two active physical positions leaves the selected prefix
unchanged and composes the original-row labels with the same
transposition. This is the exact history update for a successful
physical pivot search before normalization. -/
def RationalPivotMinorHistory.swap
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (first second : Fin m)
    (hfirst : rank ≤ first.val)
    (hsecond : rank ≤ second.val) :
    RationalPivotMinorHistory source rank
      (rationalMatrixSwapRowsProgram.run
        ((first.val, second.val), rows)) := by
  refine {
    rowCount := ?_
    rowWidth := ?_
    rowLabel := (Equiv.swap first second).trans history.rowLabel
    pivotRows := history.pivotRows
    pivotColumns := history.pivotColumns
    prefixNonzero := history.prefixNonzero
    activeEntry := ?_ }
  · rw [rationalMatrixSwapRowsProgram_length]
    exact history.rowCount
  · intro row
    rw [rationalMatrixSwapRowsProgram_getD rows
      history.rowCount first second row]
    exact history.rowWidth (Equiv.swap first second row)
  · intro row hactive column
    rw [rationalMatrixSwapRowsProgram_getD rows
      history.rowCount first second row]
    have hnew : rank ≤ (Equiv.swap first second row).val := by
      by_cases hrfirst : row = first
      · subst row
        simpa using hsecond
      · by_cases hrsecond : row = second
        · subst row
          simpa [hrfirst] using hfirst
        · simpa [Equiv.swap_apply_of_ne_of_ne hrfirst hrsecond]
          using hactive
    exact history.activeEntry
      (Equiv.swap first second row) hnew column

end SymPlGH.Bridge
