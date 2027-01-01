module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseEliminationTerminal

/-!
# A pivot-free symmetric full-polar table is zero

The physical searches exhaust diagonal cells and the strict upper
triangle. With an explicitly symmetric table, a pivot-free output
therefore has zero in every in-range cell. This is the terminal
condition needed for an orthogonal unary-block Gauss sum. Symmetry
of a represented full polar form follows algebraically from its
mod-four quadratic phase, but is kept as a premise here.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The matrix of the table is symmetric. -/
def BooleanFullPhaseTable.Symmetric
    (table : BooleanFullPhaseBranchInput) : Prop :=
  ∀ i j, i < table.1.length → j < table.1.length →
    booleanMatrixGet table.1 (i, j) =
      booleanMatrixGet table.1 (j, i)

/-- A table without pivots has no diagonal pivot. -/
theorem booleanFullPhase_noPivot_noDiagonal
    (table : BooleanFullPhaseBranchInput)
    (hterminal : booleanFullPhaseBranchPivotBit table =
      false) :
    booleanCompleteDiagonalSearchProgram.run table.1 =
      none := by
  cases hsearch :
      booleanCompleteDiagonalSearchProgram.run table.1 with
  | none => rfl
  | some pivot =>
      have hdiag :
          booleanFullPhaseDiagonalFound table = true :=
        (booleanFullPhaseDiagonalFound_iff table).mpr
          ⟨pivot, by
            simpa [booleanFullDiagonalShrink,
              booleanFullDiagonalStep] using hsearch⟩
      have hbranch :
          (booleanFullPhaseBranchShrink table).2.1 =
            some pivot := by
        simp [booleanFullPhaseBranchShrink,
          hdiag, booleanFullDiagonalShrink,
          booleanFullDiagonalStep, ← hsearch]
      have hfound :=
        (booleanFullPhaseBranchPivotBit_iff table).mpr
          ⟨pivot, hbranch⟩
      simp [hterminal] at hfound

/-- A table without pivots has no upper-triangular pivot. -/
theorem booleanFullPhase_noPivot_noUpper
    (table : BooleanFullPhaseBranchInput)
    (hterminal : booleanFullPhaseBranchPivotBit table =
      false) :
    booleanCompletePivotSearchProgram.run table.1 =
      none := by
  have hdiagSearch := booleanFullPhase_noPivot_noDiagonal
    table hterminal
  have hdiag : booleanFullPhaseDiagonalFound table =
      false := by
    have hnone : (booleanFullDiagonalShrink table).1 =
        none := by
      simpa [booleanFullDiagonalShrink,
        booleanFullDiagonalStep] using hdiagSearch
    have hnot := (booleanFullPhaseDiagonalFound_iff
      table).not.mpr (by
        intro hex
        obtain ⟨pivot, hpivot⟩ := hex
        simp [hnone] at hpivot)
    cases h : booleanFullPhaseDiagonalFound table <;>
      simp_all
  cases hsearch :
      booleanCompletePivotSearchProgram.run table.1 with
  | none => rfl
  | some pivot =>
      have hbranch :
          (booleanFullPhaseBranchShrink table).2.1 =
            some pivot := by
        simp [booleanFullPhaseBranchShrink,
          hdiag, booleanFullPhasePairShrink,
          booleanFullPhaseStep, ← hsearch]
      have hfound :=
        (booleanFullPhaseBranchPivotBit_iff table).mpr
          ⟨pivot, hbranch⟩
      simp [hterminal] at hfound

/-- Every in-range physical cell vanishes under explicit symmetry
and the checked pivot-free condition. -/
theorem booleanFullPhase_noPivot_symmetric_zero
    (table : BooleanFullPhaseBranchInput)
    (hsymmetric : BooleanFullPhaseTable.Symmetric table)
    (hterminal : booleanFullPhaseBranchPivotBit table =
      false)
    (i j : ℕ)
    (hi : i < table.1.length)
    (hj : j < table.1.length) :
    booleanMatrixGet table.1 (i, j) = false := by
  have hdiagonal :=
    (booleanCompleteDiagonalSearch_none_iff
      table.1).mp
        (booleanFullPhase_noPivot_noDiagonal
          table hterminal)
  have hupper := booleanFullPhase_noPivot_noUpper
    table hterminal
  rw [booleanCompletePivotSearchProgram_run] at hupper
  rcases lt_trichotomy i j with hij | heq | hji
  · by_cases hbit : booleanMatrixGet table.1
        (i, j) = true
    · obtain ⟨pivot, hpivot⟩ :=
        booleanCompletePivotSearch_exists
          table.1 i j hi hj hij hbit
      rw [booleanCompletePivotSearchProgram_run,
        hupper] at hpivot
      cases hpivot
    · cases h : booleanMatrixGet table.1 (i, j) <;>
        simp_all
  · subst j
    exact hdiagonal i hi
  · rw [hsymmetric i j hi hj]
    by_cases hbit : booleanMatrixGet table.1
        (j, i) = true
    · obtain ⟨pivot, hpivot⟩ :=
        booleanCompletePivotSearch_exists
          table.1 j i hj hi hji hbit
      rw [booleanCompletePivotSearchProgram_run,
        hupper] at hpivot
      cases hpivot
    · cases h : booleanMatrixGet table.1 (j, i) <;>
        simp_all

/-- The direct costed elimination's terminal residual table is
entrywise zero whenever its represented full-polar matrix is
symmetric. The symmetry premise remains explicit at this layer. -/
theorem booleanFullPhaseElimination_terminal_zero
    (table : BooleanFullPhaseBranchInput)
    (hwell : BooleanFullPhaseTable.WellFormed table)
    (hsymmetric : BooleanFullPhaseTable.Symmetric
      (booleanFullPhaseElimination table).1)
    (i j : ℕ)
    (hi : i <
      (booleanFullPhaseElimination table).1.1.length)
    (hj : j <
      (booleanFullPhaseElimination table).1.1.length) :
    booleanMatrixGet
      (booleanFullPhaseElimination table).1.1
      (i, j) = false :=
  booleanFullPhase_noPivot_symmetric_zero
    (booleanFullPhaseElimination table).1
    hsymmetric
    (booleanFullPhaseElimination_terminal table hwell)
    i j hi hj

end SymPlGH.Complexity.Structured
