module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseShrinkSymmetry

/-!
# Symmetry survives the costed full-phase elimination loop

The complete physical branch selects only genuine pivots. Each
checked shrink packet preserves total matrix symmetry after its
row-major reconstruction and deletion. The bounded ordinary fold
therefore carries symmetry to its terminal table. Combined with
the exhaustive pivot searches, this makes the residual polar table
entrywise zero on every well-formed symmetric input.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- One elimination step preserves symmetry of the polar matrix. -/
theorem booleanFullPhaseElimStep_preserves_symmetric
    (state : BooleanFullPhaseElimState)
    (hsymmetric : BooleanMatrixSymmetricTotal
      state.1.1) :
    BooleanMatrixSymmetricTotal
      (booleanFullPhaseElimStep state).1.1 := by
  by_cases hfound : booleanFullPhaseBranchPivotBit
      state.1 = true
  · by_cases hdiag : booleanFullPhaseDiagonalFound
        state.1 = true
    · obtain ⟨pivot, hpivot⟩ :=
        (booleanFullPhaseBranchPivotBit_iff
          state.1).mp hfound
      have hpivot' :
          (booleanFullDiagonalShrink state.1).1 =
            some pivot := by
        simpa [booleanFullPhaseBranchShrink,
          hdiag] using hpivot
      have hnext :=
        booleanFullDiagonalShrink_symmetric
          state.1 hsymmetric pivot hpivot'
      simpa [booleanFullPhaseElimStep,
        hfound, booleanFullPhaseBranchShrink,
        hdiag] using hnext
    · have hdiag' : booleanFullPhaseDiagonalFound
          state.1 = false := by
        cases h : booleanFullPhaseDiagonalFound
            state.1 <;> simp_all
      obtain ⟨pivot, hpivot⟩ :=
        (booleanFullPhaseBranchPivotBit_iff
          state.1).mp hfound
      have hpivot' :
          (booleanFullPhasePairShrink state.1).1 =
            some pivot := by
        simpa [booleanFullPhaseBranchShrink,
          hdiag'] using hpivot
      have hnext :=
        booleanFullPhasePairShrink_symmetric
          state.1 hsymmetric pivot hpivot'
      simpa [booleanFullPhaseElimStep,
        hfound, booleanFullPhaseBranchShrink,
        hdiag'] using hnext
  · simpa [booleanFullPhaseElimStep,
      hfound] using hsymmetric

/-- Every finite run of elimination steps preserves symmetry of the polar matrix. -/
theorem booleanFullPhaseElimPrefix_symmetric
    (state : BooleanFullPhaseElimState)
    (hsymmetric : BooleanMatrixSymmetricTotal
      state.1.1)
    (markers : List ℕ) :
    BooleanMatrixSymmetricTotal
      (stateAfter booleanFullPhaseElimClient.run
        state markers).1.1 := by
  induction markers generalizing state with
  | nil => simpa using hsymmetric
  | cons marker markers ih =>
      change BooleanMatrixSymmetricTotal
        (stateAfter booleanFullPhaseElimClient.run
          (booleanFullPhaseElimClient.run
            (state, marker)) markers).1.1
      rw [booleanFullPhaseElimClient_run]
      exact ih (booleanFullPhaseElimStep state)
        (booleanFullPhaseElimStep_preserves_symmetric
          state hsymmetric)

/-- Full elimination of a well-formed symmetric table gives a symmetric polar matrix. -/
theorem booleanFullPhaseElimination_symmetric
    (table : BooleanFullPhaseBranchInput)
    (hwell : BooleanFullPhaseTable.WellFormed table)
    (hsymmetric : BooleanMatrixSymmetricTotal
      table.1) :
    BooleanMatrixSymmetricTotal
      (booleanFullPhaseElimination table).1.1 := by
  rw [booleanFullPhaseElimination_eq_fold
    table hwell, foldWords_eq_stateAfter]
  exact booleanFullPhaseElimPrefix_symmetric
    (booleanFullPhaseElimInitial table)
    hsymmetric (List.range table.1.length)

/-- Full physical elimination leaves only a zero polar table on
well-formed symmetric inputs. -/
theorem booleanFullPhaseElimination_zeroPolar
    (table : BooleanFullPhaseBranchInput)
    (hwell : BooleanFullPhaseTable.WellFormed table)
    (hsymmetric : BooleanMatrixSymmetricTotal
      table.1)
    (i j : ℕ)
    (hi : i <
      (booleanFullPhaseElimination table).1.1.length)
    (hj : j <
      (booleanFullPhaseElimination table).1.1.length) :
    booleanMatrixGet
      (booleanFullPhaseElimination table).1.1
      (i, j) = false := by
  exact booleanFullPhaseElimination_terminal_zero
    table hwell
    (fun x y _ _ =>
      booleanFullPhaseElimination_symmetric
        table hwell hsymmetric x y)
    i j hi hj

end SymPlGH.Complexity.Structured
