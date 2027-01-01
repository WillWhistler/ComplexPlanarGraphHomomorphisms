module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimPrefixBound

/-!
# Bounded full-phase elimination reaches a pivot-free table

Each successful transition removes at least one physical matrix row;
when no pivot is found, the transition is the identity. Thus one
marker per original row suffices to reach a fixed point. This is a
structural termination theorem for the ordinary loop and does not
yet assert that the residual phase sum has been evaluated.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- An elimination step on a table without pivots leaves the state unchanged. -/
theorem booleanFullPhaseElimStep_eq_self_of_noPivot
    (state : BooleanFullPhaseElimState)
    (hno : booleanFullPhaseBranchPivotBit state.1 = false) :
    booleanFullPhaseElimStep state = state := by
  simp [booleanFullPhaseElimStep, hno]

/-- A successful physical pivot strictly decreases the current
number of matrix rows. -/
theorem booleanFullPhaseElimStep_dimension_decrease
    (state : BooleanFullPhaseElimState)
    (hfound : booleanFullPhaseBranchPivotBit state.1 = true) :
    (booleanFullPhaseElimStep state).1.1.length <
      state.1.1.length := by
  by_cases hdiag : booleanFullPhaseDiagonalFound state.1 = true
  · obtain ⟨pivot, hpivot⟩ :=
      (booleanFullPhaseBranchPivotBit_iff state.1).mp
        hfound
    have hpivot' :
        (booleanFullDiagonalShrink state.1).1 =
          some pivot := by
      simpa [booleanFullPhaseBranchShrink, hdiag]
        using hpivot
    have hdim :=
      (booleanFullDiagonalShrink_matrixShape
        state.1 pivot hpivot').1
    obtain ⟨_, hpos, _, _⟩ :=
      booleanFullDiagonalShrink_selected_sound
        state.1 pivot hpivot'
    simp [booleanFullPhaseElimStep, hfound,
      booleanFullPhaseBranchShrink, hdiag,
      hdim]
    omega
  · have hdiag' : booleanFullPhaseDiagonalFound
        state.1 = false := by
      cases h : booleanFullPhaseDiagonalFound state.1 <;>
        simp_all
    obtain ⟨pivot, hpivot⟩ :=
      (booleanFullPhaseBranchPivotBit_iff state.1).mp
        hfound
    have hpivot' :
        (booleanFullPhasePairShrink state.1).1 =
          some pivot := by
      simpa [booleanFullPhaseBranchShrink, hdiag']
        using hpivot
    have hdim :=
      (booleanFullPhasePairShrink_matrixShape
        state.1 pivot hpivot').1
    obtain ⟨_, hpos, horder, _⟩ :=
      booleanFullPhasePairShrink_selected_sound
        state.1 pivot hpivot'
    simp [booleanFullPhaseElimStep, hfound,
      booleanFullPhaseBranchShrink, hdiag',
      hdim]
    omega

/-- An empty table has no pivot. -/
theorem booleanFullPhaseBranchPivotBit_false_of_empty
    (state : BooleanFullPhaseElimState)
    (hempty : state.1.1.length = 0) :
    booleanFullPhaseBranchPivotBit state.1 = false := by
  have hmatrix : state.1.1 = [] :=
    List.length_eq_zero_iff.mp hempty
  simp [booleanFullPhaseBranchPivotBit,
    booleanMatrixGet, hmatrix]

/-- Every finite run of elimination steps on a table without pivots leaves the state unchanged. -/
theorem booleanFullPhaseElimPrefix_eq_self_of_noPivot
    (state : BooleanFullPhaseElimState)
    (hno : booleanFullPhaseBranchPivotBit state.1 = false)
    (markers : List ℕ) :
    stateAfter booleanFullPhaseElimClient.run
      state markers = state := by
  induction markers with
  | nil => rfl
  | cons marker markers ih =>
      change stateAfter booleanFullPhaseElimClient.run
        (booleanFullPhaseElimClient.run
          (state, marker)) markers = state
      rw [booleanFullPhaseElimClient_run,
        booleanFullPhaseElimStep_eq_self_of_noPivot
          state hno]
      exact ih

/-- Any list of at least as many physical markers as current rows
reaches a table with no available diagonal or upper-pair pivot. -/
theorem booleanFullPhaseElimPrefix_terminal
    (state : BooleanFullPhaseElimState)
    (markers : List ℕ)
    (hmarkers : state.1.1.length ≤ markers.length) :
    booleanFullPhaseBranchPivotBit
      (stateAfter booleanFullPhaseElimClient.run
        state markers).1 = false := by
  induction markers generalizing state with
  | nil =>
      have hzero : state.1.1.length = 0 := by
        simpa using hmarkers
      simpa using
        booleanFullPhaseBranchPivotBit_false_of_empty
          state hzero
  | cons marker markers ih =>
      by_cases hfound :
          booleanFullPhaseBranchPivotBit state.1 = true
      · have hdrop :=
          booleanFullPhaseElimStep_dimension_decrease
            state hfound
        have hremaining :
            (booleanFullPhaseElimStep state).1.1.length ≤
              markers.length := by
          simp only [List.length_cons] at hmarkers
          omega
        change booleanFullPhaseBranchPivotBit
          (stateAfter booleanFullPhaseElimClient.run
            (booleanFullPhaseElimClient.run
              (state, marker)) markers).1 = false
        rw [booleanFullPhaseElimClient_run]
        exact ih (booleanFullPhaseElimStep state)
          hremaining
      · have hno :
            booleanFullPhaseBranchPivotBit state.1 =
              false := by
          cases h : booleanFullPhaseBranchPivotBit state.1 <;>
            simp_all
        change booleanFullPhaseBranchPivotBit
          (stateAfter booleanFullPhaseElimClient.run
            (booleanFullPhaseElimClient.run
              (state, marker)) markers).1 = false
        rw [booleanFullPhaseElimClient_run,
          booleanFullPhaseElimStep_eq_self_of_noPivot
            state hno,
          booleanFullPhaseElimPrefix_eq_self_of_noPivot
            state hno markers]
        exact hno

end SymPlGH.Complexity.Structured
