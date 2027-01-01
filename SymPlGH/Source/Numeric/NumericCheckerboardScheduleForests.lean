module

public import SymPlGH.Source.Numeric.NumericCheckerboardForestStep
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleGeometry

/-!
# Both source forests along the complete numbered schedule

The exact rows identify the current plane map. At a live round use
the selector's eligible dart, retain the original mate invariant,
and advance both typed forest reads through the same printed cut.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

private theorem numericSuccessorTable_injective {n : ℕ} {first second : Fin n → Fin n}
    (same : numericSuccessorTable first = numericSuccessorTable second) : first = second := by
  funext d
  apply Fin.ext
  rw [← numericSuccessorTable_getD first d,← numericSuccessorTable_getD second d,same]

/-- Complete numbered rotation and pairing rows determine their map. -/
theorem checkerboardMoveRows_injective : Function.Injective (fun code : MapCode => code.checkerboardMoveRows) := by
  intro first second same
  cases first with
  | mk n rotation pairing =>
    cases second with
    | mk m nextRotation nextPairing =>
      have count := congrArg (fun rows : NumericCheckerboardMap => rows.1.length) same
      change (numericSuccessorTable rotation).length = (numericSuccessorTable nextRotation).length at count
      rw [numericSuccessorTable_length,numericSuccessorTable_length] at count
      subst m
      have rot := numericSuccessorTable_injective (congrArg Prod.fst same)
      have pairs := numericSuccessorTable_injective (congrArg Prod.snd same)
      change rotation = nextRotation at rot
      change pairing = nextPairing at pairs
      subst nextRotation
      subst nextPairing
      rfl

private theorem prefix_forests (source : MapCode) (well : source.WellFormed) (state : NumericCheckerboardScheduleState)
    (geometry : ∃ current : MapCode, state.1.2.1 = current.checkerboardMoveRows ∧
      current.CheckerboardContinuation state.1.2.2)
    (old : source.CheckerboardForestState well state)
    (pairing : NumericCheckerboardOriginalPairing (numericSuccessorTable source.pairing) state) (clock : List Unit) :
    source.CheckerboardForestState well (stateAfter numericCheckerboardScheduleTickProgram.run state clock) := by
  induction clock generalizing state with
  | nil => exact old
  | cons tick clock ih =>
    change source.CheckerboardForestState well (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state,tick)) clock)
    obtain ⟨current,rows,continuation⟩ := geometry
    rcases continuation with ⟨noDarts,zero⟩ | ⟨plane,root,read,⟨colour⟩⟩
    · have empty : state.1.2.1.1 = [] := by
        apply List.length_eq_zero_iff.mp
        rw [rows,numericSuccessorTable_length,noDarts]
      rw [numericCheckerboardScheduleTickProgram_empty state empty tick]
      exact ih state ⟨current,rows,Or.inl ⟨noDarts,zero⟩⟩ old pairing
    · obtain ⟨oldMap,_,oldRows,origin,forest⟩ := old
      have sameMap := checkerboardMoveRows_injective (oldRows.symm.trans rows)
      subst oldMap
      obtain ⟨kind,dart,bound,selected,eligible⟩ := current.numericCheckerboardMoveSelector_total plane colour root
      let chosen : Fin current.dartCount := ⟨dart,bound⟩
      let address : NumericCheckerboardMoveAddress := (kind,dart)
      have selectedNow : numericCheckerboardMoveSelectorProgram.run state.1.2 = some address := by
        rw [show state.1.2 = (current.checkerboardMoveRows,root.val) from Prod.ext rows read.symm]
        exact selected
      have nextForest := source.checkerboardForest_advance well current plane colour rows origin forest pairing
        read.symm kind eligible
      have nextPairing := numericCheckerboardScheduleAdvance_originalPairing (numericSuccessorTable source.pairing)
        state pairing current plane.1 rows kind chosen
      obtain ⟨nextMap,_,_,nextRows,nextRoot⟩ := current.numericCheckerboardLocalCut_continuation plane colour kind eligible
      have sameCut : (numericCheckerboardScheduleAdvance state address).1.2 =
          (numericCheckerboardLocalCut current.checkerboardMoveRows root.val address).2 := by
        change (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 address).2 = _
        rw [rows,← read]
      rw [numericCheckerboardScheduleTickProgram_run,selectedNow]
      apply ih _ ⟨nextMap,?_,?_⟩ nextForest nextPairing
      · exact (congrArg Prod.fst sameCut).trans nextRows
      · rw [congrArg Prod.snd sameCut]
        exact nextRoot

/-- Every prefix reads the current vertex and face orbits through
the actual original-edge forests of its printed history. -/
theorem numericCheckerboardSchedulePrefix_forests (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring) (root : Fin code.dartCount)
    (clock : List Unit) :
    code.CheckerboardForestState plane.1 (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) clock) :=
  prefix_forests code plane.1 _ ⟨code,rfl,Or.inr ⟨plane,root,rfl,⟨colour⟩⟩⟩
    ⟨code,plane.1,rfl,id,code.checkerboardForestRead_initial plane.1 root.val⟩
    (numericCheckerboardScheduleInitial_originalPairing code root.val) clock

end SymPlGH.Source.MapCode
