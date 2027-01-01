module

public import SymPlGH.Bridge.Rational.RationalHistoryColumnFinite
public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteZero
public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteFold
public import SymPlGH.Complexity.Structured.RationalMatrixColumnSourceProgram
public import SymPlGH.Bridge.Rational.RationalColumnPivotFinite
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnProgram
/-!
# Active-row zero columns in rational Gaussian elimination

An ordered column pass preserves zeros already present throughout
the active suffix. A successful pivot clears its own column below
the new rank; a sentinel scan witnesses that the selected column was
already zero throughout the old active suffix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

/-- Every active row has zero in the stated coefficient column. -/
def RationalActiveColumnZero
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (rank : ℕ) (column : Fin n) : Prop :=
  ∀ row : Fin m, rank ≤ row.val → A row column = 0

/-- Swapping rows keeps the active column zero. -/
theorem rationalActiveColumnZero_swap
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (column : Fin n) (first second : Fin m)
    (hfirst : rank ≤ first.val)
    (hsecond : rank ≤ second.val)
    (hzero : RationalActiveColumnZero A rank column) :
    RationalActiveColumnZero
      (rationalSwapRowsMatrix A first second)
      rank column := by
  intro row hrow
  by_cases hrowFirst : row = first
  · subst row
    simpa [rationalSwapRowsMatrix] using
      hzero second hsecond
  by_cases hrowSecond : row = second
  · subst row
    simpa [rationalSwapRowsMatrix] using
      hzero first hfirst
  have hswap :
      (@Equiv.swap (Fin m) (Classical.decEq (Fin m))
        first second) row = row :=
    @Equiv.swap_apply_of_ne_of_ne
      (Fin m) (Classical.decEq (Fin m))
      first second row hrowFirst hrowSecond
  unfold rationalSwapRowsMatrix
  exact (congrArg (fun readRow : Fin m =>
    A readRow column) hswap).trans (hzero row hrow)

/-- Scaling a row keeps the active column zero. -/
theorem rationalActiveColumnZero_scale
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (column : Fin n) (source : Fin m)
    (scalar : ℚ)
    (hzero : RationalActiveColumnZero A rank column) :
    RationalActiveColumnZero
      (rationalScaleRowMatrix A source scalar)
      rank column := by
  intro row hrow
  by_cases heq : row = source
  · subst row
    simp [rationalScaleRowMatrix, hzero source hrow]
  · simpa [rationalScaleRowMatrix, heq] using
      hzero row hrow

/-- Adding a multiple of a row keeps the active column zero. -/
theorem rationalActiveColumnZero_add
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (column : Fin n) (target source : Fin m)
    (scalar : ℚ)
    (hsource : rank ≤ source.val)
    (hzero : RationalActiveColumnZero A rank column) :
    RationalActiveColumnZero
      (rationalAddRowMatrix A target source scalar)
      rank column := by
  intro row hrow
  by_cases heq : row = target
  · subst row
    simp [rationalAddRowMatrix,
      hzero target hrow, hzero source hsource]
  · simpa [rationalAddRowMatrix, heq] using
      hzero row hrow

/-- An arbitrary finite suffix elimination preserves each old active
zero column because its source row lies in the active suffix. -/
theorem rationalActiveColumnZero_eliminationFold
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (pivotColumn column : Fin n)
    (source : Fin m)
    (hsource : rank ≤ source.val)
    (targets : List (Fin m))
    (hzero : RationalActiveColumnZero A rank column) :
    RationalActiveColumnZero
      (rationalColumnEliminateFiniteFold
        A b pivotColumn source targets).matrix
      rank column := by
  induction targets generalizing A b with
  | nil => exact hzero
  | cons target rest ih =>
      apply ih
      exact rationalActiveColumnZero_add
        A column target source (-A target pivotColumn)
          hsource hzero

/-- Every typed row strictly after the pivot source is among the
physical suffix targets. -/
theorem rationalMatrixSuffixFinTargets_cover
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (start row : Fin m)
    (hafter : start.val < row.val) :
    row ∈ rationalMatrixSuffixFinTargets A b start := by
  have hphysical : row.val ∈
      rationalMatrixSuffixTargetsProgram.run
        (start.val,
          List.ofFn fun sourceRow : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b sourceRow)) := by
    apply rationalMatrixSuffixTargetsProgram_cover
    · simp
    · exact hafter
  have hmap : row.val ∈
      (rationalMatrixSuffixFinTargets A b start).map Fin.val := by
    rw [rationalMatrixSuffixFinTargets_values]
    exact hphysical
  obtain ⟨target, htarget, heq⟩ := List.mem_map.mp hmap
  have hsame : target = row := Fin.ext heq
  simpa [hsame] using htarget

/-- A sentinel scan of an aligned augmented system means every
active coefficient in that column is zero. -/
theorem rationalColumnPivotProgram_sentinel_activeZero
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start : Fin m)
    (hnone : rationalColumnPivotProgram.run
      ((column.val, start.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)) = m) :
    RationalActiveColumnZero A start.val column := by
  intro row hrow
  let rows := List.ofFn fun sourceRow : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b sourceRow)
  have hsentinel : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = rows.length := by
    simpa [rows] using hnone
  have hscan :=
    (rationalColumnPivotProgram_eq_rowCount_iff
      column.val start.val rows
      (by simp [rows])).mp hsentinel
  let values := rows.map fun sourceRow =>
    sourceRow[column.val]?.getD 0
  have hoffset : row.val - start.val <
      (values.drop start.val).length := by
    simp [values, rows]
    omega
  have hvalue := hscan
    ((values.drop start.val)[row.val - start.val])
      (List.getElem_mem hoffset)
  rw [List.getElem_drop] at hvalue
  have hposition : start.val + (row.val - start.val) =
      row.val := by omega
  have hrowValues : row.val < values.length := by
    simp [values, rows]
  have hvalue' : values[row.val] = 0 := by
    simpa only [hposition] using hvalue
  have hentry : values[row.val] =
      rationalRowCoordinate
        (rows[row.val]?.getD []) column.val := by
    have hrowRows : row.val < rows.length := by
      simp [rows]
    simp [values, rationalRowCoordinate,
      List.getElem?_eq_getElem hrowRows]
  rw [hentry, rationalAugmentedList_target_entry
    A b row column] at hvalue'
  exact hvalue'

end SymPlGH.Bridge
