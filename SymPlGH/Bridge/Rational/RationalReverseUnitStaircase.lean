module

public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteSourceZero
public import SymPlGH.Bridge.Rational.RationalSelfUnitPivotStep
public import SymPlGH.Bridge.Rational.RationalTwoPassInverseFirstSweepFinite

/-!
# Reverse-sweep staircase of an inverse tableau

After reversing a unit upper-triangular first tableau, active row
`r` has a unit at column `Fin.rev r`, zeros to its left, and zeros
in the columns already processed from the right. Each self-unit
pivot turns its row into a basis row and preserves this shape.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

variable {n : ℕ}

/-- The finite left-block shape after `cutoff` descending pivots.
Rows before the cutoff are basis rows in reversed column order. -/
def RationalReverseUnitStaircase
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (cutoff : ℕ) : Prop :=
  (∀ row : Fin n, row.val < cutoff →
    ∀ column : Fin n,
      A row (Fin.castAdd n column) =
        if column = Fin.rev row then 1 else 0) ∧
  (∀ row : Fin n, cutoff ≤ row.val →
    (∀ column : Fin n,
      column.val < (Fin.rev row).val →
        A row (Fin.castAdd n column) = 0) ∧
    A row (Fin.castAdd n (Fin.rev row)) = 1 ∧
    (∀ column : Fin n,
      n - cutoff ≤ column.val →
        A row (Fin.castAdd n column) = 0))

/-- Reversing the rows of a unit upper-triangular first tableau
establishes the descending staircase before the first pivot. -/
theorem rationalReverseUnitStaircase_initial
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (hupper : RationalUnitUpperPrefix A n) :
    RationalReverseUnitStaircase
      (A.submatrix Fin.rev id) 0 := by
  constructor
  · intro row hrow
    omega
  · intro row _
    obtain ⟨hzero, hunit⟩ :=
      hupper (Fin.rev row) (Fin.rev row).isLt
    refine ⟨?_, ?_, ?_⟩
    · intro column hcolumn
      exact hzero (Fin.castAdd n column) (by
        simpa only [Fin.val_castAdd] using hcolumn)
    · exact hunit (Fin.castAdd n (Fin.rev row)) (by
        simp only [Fin.val_castAdd])
    · intro column hcolumn
      omega

/-- The active row is a basis row of the left block: its unit is
at the next descending pivot column. -/
theorem rationalReverseUnitStaircase_activeBasis
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (cutoff : ℕ)
    (hshape : RationalReverseUnitStaircase A cutoff)
    (start : Fin n) (hstart : start.val = cutoff)
    (column : Fin n) :
    A start (Fin.castAdd n column) =
      if column = Fin.rev start then 1 else 0 := by
  obtain ⟨hleft, hunit, hright⟩ :=
    hshape.2 start (by omega)
  by_cases heq : column = Fin.rev start
  · subst column
    simpa using hunit
  · rw [ite_eq_right heq]
    by_cases hlt : column.val < (Fin.rev start).val
    · exact hleft column hlt
    · have hgt : (Fin.rev start).val < column.val := by
        have hne : column.val ≠ (Fin.rev start).val := by
          intro hval
          exact heq (Fin.ext hval)
        omega
      exact hright column (by
        have hrev : (Fin.rev start).val =
            n - 1 - cutoff := by
          simp only [Fin.val_rev, hstart]
          omega
        omega)

/-- Suffix elimination leaves the pivot row and all preceding rows
unchanged. -/
theorem rationalMatrixSuffixFinite_beforeRow
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (b : Fin n → ℚ)
    (pivotColumn : Fin (n + n))
    (start row : Fin n)
    (hrow : row.val ≤ start.val)
    (readColumn : Fin (n + n)) :
    (rationalColumnEliminateFiniteFold A b pivotColumn start
      (rationalMatrixSuffixFinTargets A b start)).matrix
        row readColumn = A row readColumn := by
  apply rationalColumnEliminateFiniteFold_other_row
  intro target htarget heq
  subst target
  have hvalue : row.val ∈
      rationalMatrixSuffixTargetsProgram.run
        (start.val,
          List.ofFn fun sourceRow : Fin n =>
            List.ofFn (rationalAugmentedMatrix
              A b sourceRow)) := by
    rw [← rationalMatrixSuffixFinTargets_values]
    exact List.mem_map.mpr ⟨row, htarget, rfl⟩
  have hafter :=
    (rationalMatrixSuffixTargetsProgram_mem_bounds
      start.val _ row.val hvalue).1
  omega

/-- One finite self-unit elimination advances the descending
staircase by one column. -/
theorem rationalReverseUnitStaircase_step
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (b : Fin n → ℚ)
    (cutoff : ℕ) (hcutoff : cutoff < n)
    (hshape : RationalReverseUnitStaircase A cutoff) :
    let start : Fin n := ⟨cutoff, hcutoff⟩
    let pivotColumn : Fin (n + n) :=
      Fin.castAdd n (Fin.rev start)
    RationalReverseUnitStaircase
      (rationalColumnEliminateFiniteFold
        A b pivotColumn start
        (rationalMatrixSuffixFinTargets A b start)).matrix
      (cutoff + 1) := by
  dsimp only
  let start : Fin n := ⟨cutoff, hcutoff⟩
  let pivotColumn : Fin (n + n) :=
    Fin.castAdd n (Fin.rev start)
  let result := rationalColumnEliminateFiniteFold
    A b pivotColumn start
    (rationalMatrixSuffixFinTargets A b start)
  have hstartVal : start.val = cutoff := rfl
  have hpivotVal : (Fin.rev start).val =
      n - (cutoff + 1) := by
    simp only [Fin.val_rev]
    rfl
  have hunit : A start pivotColumn = 1 := by
    exact (hshape.2 start (by rw [hstartVal])).2.1
  have hsource (column : Fin n)
      (hne : column ≠ Fin.rev start) :
      A start (Fin.castAdd n column) = 0 := by
    rw [rationalReverseUnitStaircase_activeBasis
      A cutoff hshape start rfl column]
    simp only [ite_eq_right hne]
  have hpreserve (column : Fin n)
      (hne : column ≠ Fin.rev start)
      (row : Fin n) :
      result.matrix row (Fin.castAdd n column) =
        A row (Fin.castAdd n column) :=
    rationalColumnEliminateFiniteFold_sourceZeroColumn
      A b pivotColumn (Fin.castAdd n column) start
      (rationalMatrixSuffixFinTargets A b start)
      (hsource column hne) row
  constructor
  · intro row hrow column
    have hbefore : row.val ≤ start.val := by
      rw [hstartVal]
      omega
    rw [rationalMatrixSuffixFinite_beforeRow
      A b pivotColumn start row hbefore]
    by_cases hprevious : row.val < cutoff
    · exact hshape.1 row hprevious column
    · have hsame : row = start := Fin.ext (by
        rw [hstartVal]
        omega)
      subst row
      exact rationalReverseUnitStaircase_activeBasis
        A cutoff hshape start rfl column
  · intro row hrow
    have hafter : start.val < row.val := by
      rw [hstartVal]
      omega
    obtain ⟨hleft, hdiag, hright⟩ :=
      hshape.2 row (by omega)
    have htarget : row ∈
        rationalMatrixSuffixFinTargets A b start :=
      rationalMatrixSuffixFinTargets_cover
        A b start row hafter
    refine ⟨?_, ?_, ?_⟩
    · intro column hcolumn
      have hne : column ≠ Fin.rev start := by
        intro heq
        subst column
        have hrevOrder :
            (Fin.rev row).val < (Fin.rev start).val := by
          simp only [Fin.val_rev]
          omega
        omega
      rw [hpreserve column hne row]
      exact hleft column hcolumn
    · have hne : Fin.rev row ≠ Fin.rev start := by
        intro heq
        exact (by omega : row ≠ start)
          (Fin.rev_injective heq)
      rw [hpreserve (Fin.rev row) hne row]
      exact hdiag
    · intro column hcolumn
      by_cases heq : column = Fin.rev start
      · subst column
        exact (rationalMatrixSuffixFinite_echelon
          A b pivotColumn start hunit).2 row htarget
      · rw [hpreserve column heq row]
        exact hright column (by
          have hneVal : column.val ≠
              (Fin.rev start).val := by
            intro hval
            exact heq (Fin.ext hval)
          have hge : (Fin.rev start).val < column.val := by
            rw [hpivotVal] at hneVal ⊢
            omega
          omega)

/-- The next word in the reversed physical range is the next
descending column index. -/
theorem rationalReverseRange_take_succ
    (cutoff : ℕ) (hcutoff : cutoff < n) :
    ((List.range n).reverse).take (cutoff + 1) =
      ((List.range n).reverse).take cutoff ++
        [n - 1 - cutoff] := by
  have hindex : cutoff < (List.range n).reverse.length := by
    simpa using hcutoff
  rw [← List.take_concat_get'
    (List.range n).reverse cutoff hindex]
  congr 1
  simp [List.getElem_reverse]

end SymPlGH.Bridge
