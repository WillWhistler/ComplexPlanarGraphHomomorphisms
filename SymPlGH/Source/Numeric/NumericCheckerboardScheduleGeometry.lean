module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleTermination
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleMateTrace

/-!
# Termination of the numbered checkerboard edits on plane maps

The shape invariant for the capped machine uses the exact
rotation and pairing rows of the successive plane maps. Every
live tick removes two edges. Empty rows represent the final
isolated vertex and keep their root sentinel through idle ticks.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

private def CheckerboardRowsValid (state : NumericCheckerboardMap × ℕ) : Prop :=
  ∃ code : MapCode, state.1 = code.checkerboardMoveRows ∧ code.CheckerboardContinuation state.2

private theorem checkerboardRowsValid_terminal
    (state : NumericCheckerboardMap × ℕ) (valid : CheckerboardRowsValid state)
    (empty : state.1.1 = []) : state = (([], []), 0) := by
  obtain ⟨code, rows, continuation⟩ := valid
  have rotation := congrArg (fun a : NumericCheckerboardMap => a.1.length) rows
  simp only [empty, List.length_nil, numericSuccessorTable_length] at rotation
  have pairing := congrArg (fun a : NumericCheckerboardMap => a.2.length) rows
  simp only [numericSuccessorTable_length, ← rotation] at pairing
  rcases continuation with ⟨_, zero⟩ | ⟨plane, _, _, _⟩
  · exact Prod.ext (Prod.ext empty (List.length_eq_zero_iff.mp pairing)) zero
  · exact (Nat.ne_of_gt plane.2.1 rotation.symm).elim

private theorem checkerboardRowsValid_step
    (state : NumericCheckerboardMap × ℕ) (valid : CheckerboardRowsValid state)
    (live : state.1.1 ≠ []) :
    ∃ address, numericCheckerboardMoveSelectorProgram.run state = some address ∧
      CheckerboardRowsValid (numericCheckerboardLocalCut state.1 state.2 address).2 ∧
      (numericCheckerboardLocalCut state.1 state.2 address).2.1.1.length + 4 =
        state.1.1.length := by
  obtain ⟨code, rows, continuation⟩ := valid
  rcases continuation with ⟨empty, _⟩ | ⟨plane, root, read, ⟨colour⟩⟩
  · have length := congrArg (fun a : NumericCheckerboardMap => a.1.length) rows
    simp only [numericSuccessorTable_length, empty] at length
    exact False.elim (live (List.length_eq_zero_iff.mp length))
  · have original : state = (code.checkerboardMoveRows, root.val) := Prod.ext rows read.symm
    rw [original]
    obtain ⟨address, selected, next, _, lost, nextRows, nextRoot⟩ :=
      code.numericCheckerboardSelectAndCut_continuation plane colour (root := root)
    refine ⟨address, selected, ⟨next, nextRows, nextRoot⟩, ?_⟩
    simp only [nextRows, checkerboardMoveRows, numericSuccessorTable_length]
    exact lost

/-- The actual costed schedule ends with the isolated-vertex code
and exactly one record per pair of original edges. -/
theorem numericCheckerboardSchedule_terminates (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin code.dartCount) :
    let after := numericCheckerboardScheduleProgram.run (code.checkerboardMoveRows, root.val)
    after.1 = ([], (([], []), 0)) ∧ after.2.length = code.dartCount / 4 := by
  have start : CheckerboardRowsValid (code.checkerboardMoveRows, root.val) :=
    ⟨code, rfl, Or.inr ⟨plane, root, rfl, ⟨colour⟩⟩⟩
  have finish := numericCheckerboardScheduleProgram_terminates_of_closed code.checkerboardMoveRows root.val
    (numericCheckerboardScheduleInputBound_mapCode code root) start
    checkerboardRowsValid_step checkerboardRowsValid_terminal
  simpa only [checkerboardMoveRows, numericSuccessorTable_length] using finish

/-- A clock with one tick per four original darts already takes
every live step and reaches the full scheduler's terminal state. -/
theorem numericCheckerboardSchedule_minimalClock (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin code.dartCount) :
    stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val)
      (List.replicate (code.dartCount/4) ()) =
      numericCheckerboardScheduleProgram.run (code.checkerboardMoveRows,root.val) := by
  let start := numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val
  let ticks := List.replicate (code.dartCount/4) ()
  let after := stateAfter numericCheckerboardScheduleTickProgram.run start ticks
  have initial : CheckerboardRowsValid start.1.2 :=
    ⟨code,rfl,Or.inr ⟨plane,root,rfl,⟨colour⟩⟩⟩
  obtain ⟨valid,total,fuel⟩ := numericCheckerboardSchedulePrefix_counts checkerboardRowsValid_step start initial ticks
  have empty : after.1.2.1.1 = [] := by
    by_contra live
    obtain ⟨address,_,_,decline⟩ := checkerboardRowsValid_step _ valid live
    have left : 4 ≤ after.1.2.1.1.length := decline ▸ Nat.le_add_left _ _
    have accounted : after.1.2.1.1.length + 4*(code.dartCount/4) = code.dartCount := by
      simpa only [start,numericCheckerboardScheduleInitial,checkerboardMoveRows,numericSuccessorTable_length,
        List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add,ticks,List.length_replicate] using
        (show after.1.2.1.1.length + 4*(start.2.length+ticks.length) =
          start.1.2.1.1.length + 4*start.2.length from
            (fuel.resolve_left live) ▸ total)
    omega
  have idle (remaining : List Unit) :
      stateAfter numericCheckerboardScheduleTickProgram.run after remaining = after := by
    induction remaining with
    | nil => rfl
    | cons tick rest ih =>
      change stateAfter numericCheckerboardScheduleTickProgram.run
        (numericCheckerboardScheduleTickProgram.run (after,tick)) rest = after
      rw [numericCheckerboardScheduleTickProgram_empty after empty tick,ih]
  rw [numericCheckerboardScheduleProgram_exact _ _ (numericCheckerboardScheduleInputBound_mapCode code root)]
  have split : List.replicate code.dartCount () = ticks ++ List.replicate (code.dartCount-code.dartCount/4) () := by
    rw [← List.replicate_add,Nat.add_sub_of_le (Nat.div_le_self ..)]
  rw [show code.checkerboardMoveRows.1.length = code.dartCount from numericSuccessorTable_length _,split,
    stateAfter_append]
  exact (idle _).symm

private theorem checkerboardRowsValid_well
    (state : NumericCheckerboardMap × ℕ) (valid : CheckerboardRowsValid state)
    (live : state.1.1 ≠ []) :
    ∃ code : MapCode, code.WellFormed ∧ state.1 = code.checkerboardMoveRows := by
  obtain ⟨code, rows, continuing⟩ := valid
  rcases continuing with ⟨empty, _⟩ | ⟨plane, _, _, _⟩
  · have length := congrArg (fun a : NumericCheckerboardMap => a.1.length) rows
    simp only [numericSuccessorTable_length, empty] at length
    exact False.elim (live (List.length_eq_zero_iff.mp length))
  · exact ⟨code, plane.1, rows⟩

/-- Each prefix retains a legal rooted checkerboard map, or the
terminal empty rows. Its numbered mate table still pairs the original
addresses through the source involution. -/
theorem numericCheckerboardSchedulePrefix_continuation (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin code.dartCount) (clock : List Unit) :
    let after := stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) clock
    (∃ current : MapCode, after.1.2.1 = current.checkerboardMoveRows ∧
      current.CheckerboardContinuation after.1.2.2) ∧
      NumericCheckerboardOriginalPairing (numericSuccessorTable code.pairing) after := by
  let start := numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val
  have startValid : CheckerboardRowsValid start.1.2 :=
    ⟨code,rfl,Or.inr ⟨plane,root,rfl,⟨colour⟩⟩⟩
  have foldValid (state : NumericCheckerboardScheduleState) (valid : CheckerboardRowsValid state.1.2)
      (ticks : List Unit) :
      CheckerboardRowsValid (stateAfter numericCheckerboardScheduleTickProgram.run state ticks).1.2 := by
    induction ticks generalizing state with
    | nil => exact valid
    | cons tick ticks ih =>
      change CheckerboardRowsValid
        (stateAfter numericCheckerboardScheduleTickProgram.run
          (numericCheckerboardScheduleTickProgram.run (state,tick)) ticks).1.2
      by_cases empty : state.1.2.1.1 = []
      · rw [numericCheckerboardScheduleTickProgram_empty state empty tick]
        exact ih state valid
      · obtain ⟨address,selected,next,_⟩ := checkerboardRowsValid_step _ valid empty
        rw [numericCheckerboardScheduleTickProgram_run,selected]
        exact ih _ next
  exact ⟨foldValid start startValid clock,
    numericCheckerboardSchedulePrefix_originalPairing checkerboardRowsValid_well checkerboardRowsValid_step
      (numericSuccessorTable code.pairing) start startValid
      (numericCheckerboardScheduleInitial_originalPairing code root.val) clock⟩

private theorem paired_prefix (source : List ℕ) (state : NumericCheckerboardScheduleState)
    (valid : CheckerboardRowsValid state.1.2) (pairing : NumericCheckerboardOriginalPairing source state)
    (paired : ∀ edit ∈ state.2, ∃ a b : ℕ,
      edit.1.2 = [a, b, source[a]?.getD 0, source[b]?.getD 0])
    (clock : List Unit) :
    ∀ edit ∈ (stateAfter numericCheckerboardScheduleTickProgram.run state clock).2, ∃ a b : ℕ,
      edit.1.2 = [a, b, source[a]?.getD 0, source[b]?.getD 0] := by
  induction clock generalizing state with
  | nil => exact paired
  | cons tick clock ih =>
    change ∀ edit ∈ (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state, tick)) clock).2, ∃ a b : ℕ,
        edit.1.2 = [a, b, source[a]?.getD 0, source[b]?.getD 0]
    by_cases empty : state.1.2.1.1 = []
    · rw [numericCheckerboardScheduleTickProgram_empty state empty tick]
      exact ih state valid pairing paired
    · obtain ⟨address, selected, nextValid, _⟩ := checkerboardRowsValid_step _ valid empty
      obtain ⟨code, well, rows⟩ := checkerboardRowsValid_well _ valid empty
      have bound := (numericCheckerboardMoveSelectorProgram_some state.1.2.1 state.1.2.2 selected).1
      have fits : address.2 < code.dartCount := by simpa only [rows, numericSuccessorTable_length] using bound
      let dart : Fin code.dartCount := ⟨address.2, fits⟩
      have pairNext := numericCheckerboardScheduleAdvance_originalPairing source state pairing code well rows
        address.1 dart
      rw [numericCheckerboardScheduleTickProgram_run, selected]
      apply ih _ nextValid pairNext
      intro edit member
      rw [numericCheckerboardScheduleAdvance_history, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact paired edit old
      · exact ⟨_, _, numericCheckerboardRetiredOriginalDarts_originalPairing source state pairing code rows
          address.1 dart⟩

/-- At every prefix the active crosswalk and the retired darts partition
the original addresses. The four darts in a record name two original
paired edges. -/
theorem numericCheckerboardSchedulePrefix_history (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin code.dartCount) (clock : List Unit) :
    let after := stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) clock
    after.1.1.length = after.1.2.1.1.length ∧
      (after.1.1 ++ numericCheckerboardRecordedDarts after.2).Perm (List.range code.dartCount) ∧
      ∀ edit ∈ after.2, ∃ a b : ℕ, edit.1.2 = [a, b,
        (numericSuccessorTable code.pairing)[a]?.getD 0,
        (numericSuccessorTable code.pairing)[b]?.getD 0] := by
  let map := code.checkerboardMoveRows
  let start := numericCheckerboardScheduleInitial map root.val
  have startValid : CheckerboardRowsValid start.1.2 :=
    ⟨code, rfl, Or.inr ⟨plane, root, rfl, ⟨colour⟩⟩⟩
  have rows (state : NumericCheckerboardMap × ℕ) (valid : CheckerboardRowsValid state) :
      ∃ next : MapCode, state.1 = next.checkerboardMoveRows := by
    obtain ⟨next, read, _⟩ := valid
    exact ⟨next, read⟩
  have partition := numericCheckerboardSchedulePrefix_sourcePartition rows checkerboardRowsValid_step
    start startValid List.length_range List.nodup_range clock
  have initial : start.1.1 ++ numericCheckerboardRecordedDarts start.2 = List.range code.dartCount := by
    simp only [start, map, checkerboardMoveRows, numericCheckerboardScheduleInitial,
      numericCheckerboardRecordedDarts, List.flatMap_nil, List.append_nil, numericSuccessorTable_length]
  rw [initial] at partition
  exact ⟨numericCheckerboardSchedulePrefix_originLength start List.length_range clock, partition,
    paired_prefix (numericSuccessorTable code.pairing) start startValid
      (numericCheckerboardScheduleInitial_originalPairing code root.val)
      (by simp [start, numericCheckerboardScheduleInitial]) clock⟩

/-- The completed history consumes every original dart once. The
four darts in a record name two paired edges of the original map. -/
theorem numericCheckerboardSchedule_history (code : MapCode) (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin code.dartCount) :
    let after := numericCheckerboardScheduleProgram.run (code.checkerboardMoveRows, root.val)
    (numericCheckerboardRecordedDarts after.2).Perm (List.range code.dartCount) ∧
      ∀ edit ∈ after.2, ∃ a b : ℕ, edit.1.2 = [a, b,
        (numericSuccessorTable code.pairing)[a]?.getD 0,
        (numericSuccessorTable code.pairing)[b]?.getD 0] := by
  let map := code.checkerboardMoveRows
  let start := numericCheckerboardScheduleInitial map root.val
  let clock := List.replicate map.1.length ()
  have run := numericCheckerboardScheduleProgram_exact map root.val
    (numericCheckerboardScheduleInputBound_mapCode code root)
  have terminal := (code.numericCheckerboardSchedule_terminates plane colour root).1
  change (numericCheckerboardScheduleProgram.run (map, root.val)).1 = _ at terminal
  rw [run] at terminal
  obtain ⟨_, partition, paired⟩ := code.numericCheckerboardSchedulePrefix_history plane colour root clock
  have empty : (stateAfter numericCheckerboardScheduleTickProgram.run start clock).1.1 = [] :=
    congrArg Prod.fst terminal
  change ((_ : List ℕ) ++ _).Perm _ at partition
  rw [empty, List.nil_append] at partition
  rw [run]
  exact ⟨partition, paired⟩

end SymPlGH.Source.MapCode
