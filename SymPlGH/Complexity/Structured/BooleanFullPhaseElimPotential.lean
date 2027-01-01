module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimSize
public import SymPlGH.Complexity.Structured.BooleanFullPhaseCappedElimination

/-!
# Conservation of physical Boolean elimination coordinates

A diagonal transition removes one matrix coordinate and records one
unary block. A pair transition removes two matrix coordinates and
records one hyperbolic block. A missing pivot leaves everything in
place. Hence the weighted count below is invariant for every step,
including malformed phase rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The potential of an elimination state: the remaining rows plus the emitted coordinates, pairs
    counted twice. -/
def booleanFullPhaseElimPotential
    (state : BooleanFullPhaseElimState) : ℕ :=
  state.1.1.length + state.2.1.length +
    2 * state.2.2.length

/-- One elimination step preserves the coordinate potential of the state. -/
theorem booleanFullPhaseElimStep_potential
    (state : BooleanFullPhaseElimState) :
    booleanFullPhaseElimPotential
      (booleanFullPhaseElimStep state) =
        booleanFullPhaseElimPotential state := by
  by_cases hfound : booleanFullPhaseBranchPivotBit
      state.1 = true
  · by_cases hdiag : booleanFullPhaseDiagonalFound
        state.1 = true
    · obtain ⟨pivot, hpivot⟩ :=
        (booleanFullPhaseBranchPivotBit_iff state.1).mp
          hfound
      have hpivot' :
          (booleanFullDiagonalShrink state.1).1 =
            some pivot := by
        simpa [booleanFullPhaseBranchShrink,
          hdiag] using hpivot
      have hdrop :=
        (booleanFullDiagonalShrink_matrixShape
          state.1 pivot hpivot').1
      obtain ⟨i, hpos, _, _⟩ :=
        booleanFullDiagonalShrink_selected_sound
          state.1 pivot hpivot'
      simp [booleanFullPhaseElimStep,
        booleanFullPhaseElimPotential,
        hfound, booleanFullPhaseBranchShrink,
        hdiag, hdrop]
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
        simpa [booleanFullPhaseBranchShrink,
          hdiag'] using hpivot
      have hdrop :=
        (booleanFullPhasePairShrink_matrixShape
          state.1 pivot hpivot').1
      obtain ⟨_, hpos, horder, _⟩ :=
        booleanFullPhasePairShrink_selected_sound
          state.1 pivot hpivot'
      simp [booleanFullPhaseElimStep,
        booleanFullPhaseElimPotential,
        hfound, booleanFullPhaseBranchShrink,
        hdiag', hdrop]
      omega
  · simp [booleanFullPhaseElimStep, hfound]

/-- The potential of the initial elimination state is the number of rows of the input matrix. -/
theorem booleanFullPhaseElimPotential_initial
    (table : BooleanFullPhaseBranchInput) :
    booleanFullPhaseElimPotential
      (booleanFullPhaseElimInitial table) =
        table.1.length := by
  simp [booleanFullPhaseElimPotential,
    booleanFullPhaseElimInitial]

end SymPlGH.Complexity.Structured
