module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleProgram

/-!
# Fuel and exact move count of the checkerboard schedule

Each successful cut consumes four darts permanently. A live rooted
map therefore needs at most one tick per original dart, including its
first visit to the empty map. The empty rows retain their zero root.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.TM2ThreadedListFold

private theorem stateAfter_empty (state : NumericCheckerboardScheduleState)
    (empty : state.1.2.1.1 = []) (clock : List Unit) :
    stateAfter numericCheckerboardScheduleTickProgram.run state clock = state := by
  induction clock with
  | nil => rfl
  | cons tick clock ih =>
    change stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state,tick)) clock = state
    rw [numericCheckerboardScheduleTickProgram_empty state empty tick,ih]

/-- The current map and the composed reverse crosswalk always have
one entry per surviving original dart. -/
theorem numericCheckerboardSchedulePrefix_originLength (state : NumericCheckerboardScheduleState)
    (align : state.1.1.length = state.1.2.1.1.length) (clock : List Unit) :
    let after := stateAfter numericCheckerboardScheduleTickProgram.run state clock
    after.1.1.length = after.1.2.1.1.length := by
  induction clock generalizing state with
  | nil => exact align
  | cons tick clock ih =>
    change
      let after := stateAfter numericCheckerboardScheduleTickProgram.run
        (numericCheckerboardScheduleTickProgram.run (state,tick)) clock
      after.1.1.length = after.1.2.1.1.length
    rw [numericCheckerboardScheduleTickProgram_run]
    cases numericCheckerboardMoveSelectorProgram.run state.1.2 with
    | none => exact ih state align
    | some address =>
      apply ih
      simp only [numericCheckerboardScheduleAdvance,List.length_map]
      exact (numericCheckerboardLocalCut_shape state.1.2.1 state.1.2.2 address).rotationLength.symm

/-- At every prefix the sum of retained darts and four darts per
record is constant. Unless the prefix reached the terminal map,
every consumed clock entry has recorded a move. -/
theorem numericCheckerboardSchedulePrefix_counts
    {Valid : NumericCheckerboardMap × ℕ → Prop}
    (move : ∀ rooted, Valid rooted → rooted.1.1 ≠ [] →
      ∃ address, numericCheckerboardMoveSelectorProgram.run rooted = some address ∧
        Valid (numericCheckerboardLocalCut rooted.1 rooted.2 address).2 ∧
        (numericCheckerboardLocalCut rooted.1 rooted.2 address).2.1.1.length + 4 = rooted.1.1.length)
    (state : NumericCheckerboardScheduleState) (valid : Valid state.1.2) (clock : List Unit) :
    let after := stateAfter numericCheckerboardScheduleTickProgram.run state clock
    Valid after.1.2 ∧ after.1.2.1.1.length + 4 * after.2.length = state.1.2.1.1.length + 4 * state.2.length ∧
      (after.1.2.1.1 = [] ∨ after.2.length = state.2.length + clock.length) := by
  induction clock generalizing state with
  | nil => exact ⟨valid,rfl,Or.inr (Nat.add_zero _).symm⟩
  | cons tick clock ih =>
    by_cases empty : state.1.2.1.1 = []
    · rw [stateAfter_empty state empty]
      exact ⟨valid,rfl,Or.inl empty⟩
    · obtain ⟨address,selected,retained,decline⟩ := move _ valid empty
      let next := numericCheckerboardScheduleAdvance state address
      have nextValid : Valid next.1.2 := retained
      have nextCount : next.1.2.1.1.length + 4 = state.1.2.1.1.length := decline
      have nextHistory : next.2.length = state.2.length + 1 := by
        simp [next,numericCheckerboardScheduleAdvance]
      obtain ⟨ok,total,fuel⟩ := ih next nextValid
      change
        let after := stateAfter numericCheckerboardScheduleTickProgram.run
          (numericCheckerboardScheduleTickProgram.run (state,tick)) clock
        Valid after.1.2 ∧
          after.1.2.1.1.length + 4 * after.2.length = state.1.2.1.1.length + 4 * state.2.length ∧
          (after.1.2.1.1 = [] ∨ after.2.length = state.2.length + (tick :: clock).length)
      rw [numericCheckerboardScheduleTickProgram_run,selected]
      refine ⟨ok,?_,?_⟩
      · exact total.trans (by omega)
      · rcases fuel with emptyAfter | completed
        · exact Or.inl emptyAfter
        · apply Or.inr
          rw [completed,nextHistory,List.length_cons]
          omega

/-- The costed schedule reaches the isolated-vertex sentinel and
prints exactly one edit for each two original edges. -/
theorem numericCheckerboardScheduleProgram_terminates_of_closed
    (map : NumericCheckerboardMap) (root : ℕ)
    (bounded : NumericCheckerboardScheduleInputBound map root)
    {Valid : NumericCheckerboardMap × ℕ → Prop}
    (initial : Valid (map,root))
    (move : ∀ rooted, Valid rooted → rooted.1.1 ≠ [] →
      ∃ address, numericCheckerboardMoveSelectorProgram.run rooted = some address ∧
        Valid (numericCheckerboardLocalCut rooted.1 rooted.2 address).2 ∧
        (numericCheckerboardLocalCut rooted.1 rooted.2 address).2.1.1.length + 4 = rooted.1.1.length)
    (terminal : ∀ rooted, Valid rooted → rooted.1.1 = [] → rooted = (([],[]),0)) :
    let after := numericCheckerboardScheduleProgram.run (map,root)
    after.1 = ([],(([],[]),0)) ∧ after.2.length = map.1.length / 4 := by
  rw [numericCheckerboardScheduleProgram_exact map root bounded]
  let start := numericCheckerboardScheduleInitial map root
  let clock := List.replicate map.1.length ()
  let after := stateAfter numericCheckerboardScheduleTickProgram.run start clock
  have oldValid : Valid start.1.2 := initial
  have count := numericCheckerboardSchedulePrefix_counts move start oldValid clock
  change Valid after.1.2 ∧ after.1.2.1.1.length + 4 * after.2.length = map.1.length + 4 * 0 ∧
    (after.1.2.1.1 = [] ∨ after.2.length = 0 + clock.length) at count
  obtain ⟨valid,total,fuel⟩ := count
  have empty : after.1.2.1.1 = [] := by
    rcases fuel with done | usesFuel
    · exact done
    · apply List.length_eq_zero_iff.mp
      simp only [clock,List.length_replicate,Nat.zero_add] at usesFuel
      omega
  have align : after.1.1.length = after.1.2.1.1.length := by
    exact numericCheckerboardSchedulePrefix_originLength start (by simp [start,numericCheckerboardScheduleInitial]) clock
  have noDarts : after.1.1 = [] := List.length_eq_zero_iff.mp (align.trans (by rw [empty]; rfl))
  change after.1 = ([],(([],[]),0)) ∧ after.2.length = map.1.length / 4
  refine ⟨Prod.ext noDarts (terminal _ valid empty),?_⟩
  simp only [empty,List.length_nil,Nat.zero_add] at total
  omega

end SymPlGH.Source
