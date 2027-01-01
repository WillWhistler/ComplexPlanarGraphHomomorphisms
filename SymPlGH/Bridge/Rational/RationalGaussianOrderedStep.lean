module

public import SymPlGH.Bridge.Rational.RationalGaussianOrderedSemantic
public import SymPlGH.Bridge.Rational.RationalColumnEliminateFiniteRank
public import SymPlGH.Bridge.Rational.RationalGaussianPastRows

/-!
# One physical ordered Gaussian step

The fixed source-paid column step has the same finite row-operation
semantics as the cleared-prefix theorem. Its found-pivot and sentinel
branches both extend the active-zero cutoff by one column.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured


/-- One ordered Gaussian column step keeps the active prefix zero and extends the rank history. -/
theorem rationalHistoryPivotStep_ordered
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n)
    (hrank : rank ≤ m)
    (hprior : RationalActivePrefixZero
      A rank column.val) :
    ∃ nextRank : ℕ,
    ∃ result : RationalRowSystem (Fin m) (Fin n),
      (rationalMatrixPivotColumnStepProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
        ((rank,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
          column.val) =
        (nextRank,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix
              result.matrix result.rhs row)) ∧
      nextRank ≤ m ∧
      RationalActivePrefixZero result.matrix nextRank
        (column.val + 1) ∧
      result.matrix.rank = A.rank ∧
      (∀ row : Fin m, row.val < rank →
        ∀ readColumn : Fin n,
          result.matrix row readColumn =
            A row readColumn) ∧
      (∀ row : Fin m, row.val = rank →
        nextRank = rank + 1 →
          result.matrix row column = 1) ∧
      (∀ row : Fin m, row.val = rank →
        nextRank = rank + 1 →
          ∀ readColumn : Fin n,
            readColumn.val < column.val →
              result.matrix row readColumn = 0) ∧
      nextRank ≤ rank + 1 ∧
      ∀ x : Fin n → ℚ,
        RationalSystem result.matrix result.rhs x ↔
          RationalSystem A b x := by
  let rows := List.ofFn fun row : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b row)
  have hrows : rows.length = m := by simp [rows]
  by_cases hactive : rank < m
  · let start : Fin m := ⟨rank, hactive⟩
    have hstart : start.val = rank := rfl
    have hactiveRows : rank < rows.length := by omega
    let pivot := rationalColumnPivotProgram.run
      ((column.val, rank), rows)
    have hpivotBound : pivot ≤ m := by
      have h := rationalColumnPivotProgram_le_rowCount
        column.val rank rows (by omega)
      simpa only [hrows] using h
    have hpivotOutput :
        (rationalColumnPivotNormalizeProgram.run
          ((column.val, rank), rows)).1 = pivot := by
      rw [rationalColumnPivotNormalizeProgram_run]
    have hpassPivot :
        ((rationalMatrixPivotColumnProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            ((column.val, rank), rows)).1 = pivot :=
      rationalMatrixPivotColumnProgram_pivot_eq_scan
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent
        column.val rank rows
    by_cases hfound : pivot < m
    · let pivotFin : Fin m := ⟨pivot, hfound⟩
      have hpivot : rationalColumnPivotProgram.run
          ((column.val, start.val), rows) =
          pivotFin.val := rfl
      have hpivotActive : rank ≤ pivotFin.val := by
        have hscanStart : rank ≤ pivot := by
          dsimp only [pivot]
          rw [rationalColumnPivotProgram_run]
          omega
        exact hscanStart
      let newA := rationalScaleRowMatrix
        (rationalSwapRowsMatrix A pivotFin start)
        start (A pivotFin column)⁻¹
      let newB := rationalScaleRowRHS
        (rationalSwapRowsRHS b pivotFin start)
        start (A pivotFin column)⁻¹
      let result := rationalColumnEliminateFiniteFold
        newA newB column start
        (rationalMatrixSuffixFinTargets newA newB start)
      have hnormalize :=
        rationalColumnPivotNormalizeProgram_augmented
          A b column start pivotFin hpivot
      have hpivotOutputStart :
          (rationalColumnPivotNormalizeProgram.run
            ((column.val, start.val), rows)).1 =
          pivot := by
        simpa only [hstart] using hpivotOutput
      have hprintedStart :
          ((rationalMatrixPivotColumnProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((column.val, start.val), rows)).2 =
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix
              result.matrix result.rhs row) := by
        rw [rationalMatrixPivotColumnProgram_run]
        simpa only [rows, hpivotOutputStart, hnormalize] using
          rationalHistoryColumnCap_augmented
            newA newB column start
      have hprinted :
          ((rationalMatrixPivotColumnProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((column.val, rank), rows)).2 =
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix
              result.matrix result.rhs row) := by
        simpa only [hstart] using hprintedStart
      have hnewPrefix : RationalActivePrefixZero
          result.matrix (rank + 1)
          (column.val + 1) :=
        rationalSuccessfulColumn_activePrefixZero
          A b column start pivotFin hstart
            hpivotActive hpivot hprior
      have hentry : A pivotFin column ≠ 0 :=
        rationalColumnPivotProgram_finite_entry_nonzero
          A b column start pivotFin hpivot
      have hmatrixRank : result.matrix.rank = A.rank := by
        calc
          result.matrix.rank = newA.rank :=
            rationalMatrixSuffixFinTargets_rank
              newA newB column start
          _ = (rationalSwapRowsMatrix A pivotFin start).rank :=
            rationalScaleRow_rank
              (rationalSwapRowsMatrix A pivotFin start)
              start (A pivotFin column)⁻¹ (inv_ne_zero hentry)
          _ = A.rank := rationalSwapRows_rank A pivotFin start
      have hfoundRows : pivot < rows.length := by
        simpa only [hrows] using hfound
      have hstep :
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
            ((rank, rows), column.val) =
          (rank + 1,
            List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix
                result.matrix result.rhs row)) := by
        rw [rationalMatrixPivotColumnStepProgram_run]
        simp only [ite_eq_left hactiveRows]
        rw [hpassPivot, ite_eq_left hfoundRows]
        exact Prod.ext rfl hprinted
      exact ⟨rank + 1, result, hstep,
        (by omega), hnewPrefix, hmatrixRank,
        (by
          intro row hrow readColumn
          exact rationalSuccessfulColumn_pastRows
            A b column start pivotFin hpivotActive
              row (by simpa only [hstart] using hrow)
              readColumn),
        (by
          intro row hrow _
          have hsame : row = start := Fin.ext hrow
          subst row
          exact (rationalMatrixSuffixFinite_echelon
            newA newB column start
              (rationalColumnPivotNormalize_finite_unit
                A b column start pivotFin hpivot)).1),
        (by
          intro row hrow _ readColumn hread
          have hsame : row = start := Fin.ext hrow
          subst row
          exact rationalSuccessfulColumn_pivotPriorZero
            A b column start pivotFin hpivotActive
              hprior readColumn hread),
        (by omega),
        fun x =>
          (rationalMatrixSuffixFinTargets_solution_iff
            newA newB column start x).trans
            (rationalColumnPivotNormalizeProgram_solution_iff
              A b column start pivotFin hpivot x)⟩
    · have hnone : pivot = m := by omega
      have hnoneRows : rationalColumnPivotProgram.run
          ((column.val, start.val), rows) = rows.length := by
        change pivot = m at hnone
        simpa only [hstart, hrows] using hnone
      have hnoop :=
        (rationalPivotMinorHistoryInitial
          (rationalAugmentedMatrix A b)).sentinelColumn_output
          start column.castSucc hnoneRows
      have hnoop' :
          ((rationalMatrixPivotColumnProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((column.val, rank), rows)).2 = rows := by
        simpa only [hstart, Fin.val_castSucc] using hnoop
      have hcurrent : RationalActiveColumnZero
          A rank column := by
        exact rationalColumnPivotProgram_sentinel_activeZero
          A b column start (by
            change pivot = m at hnone
            simpa only [hstart] using hnone)
      have hnewPrefix : RationalActivePrefixZero
          A rank (column.val + 1) := by
        intro readColumn hread
        by_cases hprevious : readColumn.val < column.val
        · exact hprior readColumn hprevious
        · have heq : readColumn = column := Fin.ext (by omega)
          subst readColumn
          exact hcurrent
      have hfoundRows : ¬ pivot < rows.length := by
        simpa only [hrows] using hfound
      have hstep :
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
            ((rank, rows), column.val) =
          (rank, rows) := by
        rw [rationalMatrixPivotColumnStepProgram_run]
        simp only [ite_eq_left hactiveRows]
        rw [hpassPivot, ite_eq_right hfoundRows, hnoop']
      exact ⟨rank, ⟨A, b⟩, hstep, hrank,
        hnewPrefix, rfl,
        (by intro row _ readColumn; rfl),
        (by intro row _ hne; omega),
        (by intro row _ hne; omega),
        (by omega),
        fun _ => Iff.rfl⟩
  · have hsentinel : rank = m := by omega
    have hstep :
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
          ((rank, rows), column.val) =
        (rank, rows) := by
      rw [rationalMatrixPivotColumnStepProgram_run]
      simp [hrows, hsentinel]
    have hnewPrefix : RationalActivePrefixZero
        A rank (column.val + 1) := by
      intro readColumn _ readRow hread
      omega
    exact ⟨rank, ⟨A, b⟩, hstep, hrank,
      hnewPrefix, rfl,
      (by intro row _ readColumn; rfl),
      (by intro row _ hne; omega),
      (by intro row _ hne; omega),
      (by omega),
      fun _ => Iff.rfl⟩

end SymPlGH.Bridge
