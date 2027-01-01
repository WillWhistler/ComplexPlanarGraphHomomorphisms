module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimStep

/-!
# Shape preservation for the physical full-phase elimination step

The next costed fold can rely on a simple public invariant: matrix
rows are square and the unary phase row is aligned with them. This
file identifies a reported pivot from the matrix bit used by the
branch program and applies the checked one- and two-variable shrink
shape lemmas. It does not assert the algebraic phase invariant.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The tag list has one entry per row and every row has the length of the matrix. -/
def BooleanFullPhaseTable.WellFormed
    (table : BooleanFullPhaseBranchInput) : Prop :=
  table.2.length = table.1.length ∧
    ∀ row ∈ table.1, row.length = table.1.length

/-- The diagonal-found bit is true exactly when the diagonal shrink selects a pivot. -/
theorem booleanFullPhaseDiagonalFound_iff
    (table : BooleanFullPhaseBranchInput) :
    booleanFullPhaseDiagonalFound table = true ↔
      ∃ pivot,
        (booleanFullDiagonalShrink table).1 = some pivot := by
  constructor
  · intro hfound
    cases hselected : (booleanFullDiagonalShrink table).1 with
    | some pivot => exact ⟨pivot, by simp⟩
    | none =>
        have hnone :
            booleanCompleteDiagonalSearchProgram.run table.1 =
              none := by
          simpa [booleanFullDiagonalShrink,
            booleanFullDiagonalStep] using hselected
        have hzero :=
          (booleanCompleteDiagonalSearch_none_iff table.1).mp
            hnone
        have hbit : booleanMatrixGet table.1 (0, 0) =
            false := by
          by_cases h : 0 < table.1.length
          · exact hzero 0 h
          · have hempty : table.1 = [] :=
              List.length_eq_zero_iff.mp (by omega)
            simp [hempty, booleanMatrixGet]
        simp [booleanFullPhaseDiagonalFound,
          hselected, hbit] at hfound
  · rintro ⟨pivot, hselected⟩
    obtain ⟨i, _, rfl, hbit⟩ :=
      booleanFullDiagonalShrink_selected_sound
        table pivot hselected
    simp [booleanFullPhaseDiagonalFound,
      hselected, hbit]

/-- The branch pivot bit is true exactly when the branch shrink selects a pivot. -/
theorem booleanFullPhaseBranchPivotBit_iff
    (table : BooleanFullPhaseBranchInput) :
    booleanFullPhaseBranchPivotBit table = true ↔
      ∃ pivot,
        (booleanFullPhaseBranchShrink table).2.1 =
          some pivot := by
  by_cases hdiag : booleanFullPhaseDiagonalFound table = true
  · obtain ⟨pivot, hselected⟩ :=
      (booleanFullPhaseDiagonalFound_iff table).mp hdiag
    obtain ⟨i, _, hpos, hcell⟩ :=
      booleanFullDiagonalShrink_selected_sound
        table pivot hselected
    subst pivot
    simp [booleanFullPhaseBranchPivotBit,
      booleanFullPhaseBranchShrink,
      hdiag, hselected, hcell]
  · have hnone :
        (booleanFullDiagonalShrink table).1 = none := by
      cases h : (booleanFullDiagonalShrink table).1 with
      | none => rfl
      | some pivot =>
          have hfound :=
            (booleanFullPhaseDiagonalFound_iff table).mpr
              ⟨pivot, h⟩
          simp [hdiag] at hfound
    have hzero : booleanMatrixGet table.1 (0, 0) =
        false := by
      simpa [booleanFullPhaseDiagonalFound,
        hnone] using hdiag
    cases hpair : (booleanFullPhasePairShrink table).1 with
    | none =>
        simp [booleanFullPhaseBranchPivotBit,
          booleanFullPhaseBranchShrink,
          hdiag, hpair, hzero]
    | some pivot =>
        have hcell :=
          (booleanFullPhasePairShrink_selected_sound
            table pivot hpair).2.2.2
        simp [booleanFullPhaseBranchPivotBit,
          booleanFullPhaseBranchShrink,
          hdiag, hpair, hcell]

/-- On a well-formed physical table, one successful transition
remains square with aligned phase tags. -/
theorem booleanFullPhaseElimStep_preserves_wellFormed
    (state : BooleanFullPhaseElimState)
    (hwell : BooleanFullPhaseTable.WellFormed state.1) :
    BooleanFullPhaseTable.WellFormed
      (booleanFullPhaseElimStep state).1 := by
  by_cases hfound : booleanFullPhaseBranchPivotBit state.1 = true
  · by_cases hdiag :
        (booleanFullPhaseBranchShrink state.1).1 = true
    · obtain ⟨pivot, hpivot⟩ :=
      (booleanFullPhaseBranchPivotBit_iff state.1).mp
        hfound
      have hdiag' : booleanFullPhaseDiagonalFound
          state.1 = true := by
        simpa [booleanFullPhaseBranchShrink] using hdiag
      have hpivot' :
        (booleanFullDiagonalShrink state.1).1 =
          some pivot := by
        simpa [booleanFullPhaseBranchShrink,
          hdiag'] using hpivot
      have hphase :=
        booleanFullDiagonalShrink_phaseLength
          state.1 pivot hpivot'
      have hshape :=
        booleanFullDiagonalShrink_matrixShape
          state.1 pivot hpivot'
      have hnext : BooleanFullPhaseTable.WellFormed
          (booleanFullDiagonalShrink state.1).2 := by
        constructor
        · omega
        · intro row hrow
          rw [hshape.1]
          exact hshape.2 row hrow
      simpa [booleanFullPhaseElimStep,
        hfound, booleanFullPhaseBranchShrink,
        hdiag'] using hnext
    · obtain ⟨pivot, hpivot⟩ :=
      (booleanFullPhaseBranchPivotBit_iff state.1).mp
        hfound
      have hdiag' : booleanFullPhaseDiagonalFound
          state.1 = false := by
        simpa [booleanFullPhaseBranchShrink] using hdiag
      have hpivot' :
        (booleanFullPhasePairShrink state.1).1 =
          some pivot := by
        simpa [booleanFullPhaseBranchShrink,
          hdiag'] using hpivot
      have hphase :=
        booleanFullPhasePairShrink_phaseLength
          state.1 pivot hpivot'
      have hshape :=
        booleanFullPhasePairShrink_matrixShape
          state.1 pivot hpivot'
      have hnext : BooleanFullPhaseTable.WellFormed
          (booleanFullPhasePairShrink state.1).2 := by
        constructor
        · omega
        · intro row hrow
          rw [hshape.1]
          exact hshape.2 row hrow
      simpa [booleanFullPhaseElimStep,
        hfound, booleanFullPhaseBranchShrink,
        hdiag'] using hnext
  · simpa [booleanFullPhaseElimStep,
      hfound] using hwell

end SymPlGH.Complexity.Structured
