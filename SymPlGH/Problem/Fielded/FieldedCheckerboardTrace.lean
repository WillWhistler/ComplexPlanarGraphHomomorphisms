module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardStep
public import SymPlGH.Problem.Fielded.FieldedCheckerboardTracks
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Emit the numbered Route S steps in chronological order

The clock is paid by the actual edit list of the connected
checkerboard schedule. Each step reads that many physical clock
frames before constructing its original and successor rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev FieldedCheckerboardTrace.Clock := listBitEncoding unitBitEncoding
open FieldedCheckerboardTrace
abbrev N_fieldedCheckerboardTrace := natBitEncoding
abbrev FieldedCheckerboardTrace.Tick := prodBitEncoding N_fieldedCheckerboardTrace unitBitEncoding
abbrev Context_fieldedCheckerboardTrace := fieldedCheckerboardClockBits R
abbrev Input_fieldedCheckerboardTrace := FieldedEvenEdgefulInput R
abbrev FieldedCheckerboardTrace.Steps := listBitEncoding fieldedCheckerboardStepBits

def physicalClockProgram : Program (Input_fieldedCheckerboardTrace R) (List Unit) (fieldedEvenEdgefulInputBits R) Clock := by
  let edit := numericCheckerboardEditBits
  let history := (projectSecond numericDegreeTwoUpdateBits (listBitEncoding edit)).comp
    (fieldedEvenCheckerboardScheduleProgram R)
  exact (mapFramedList (constant edit unitBitEncoding ())).comp history

abbrev moveCount (input : Input_fieldedCheckerboardTrace R) :=
  ((fieldedEvenCheckerboardScheduleProgram R).run input).2.length

private theorem physicalClockProgram_exact (input : Input_fieldedCheckerboardTrace R) :
    (physicalClockProgram R).run input = List.replicate (moveCount R input) () := by
  simp only [physicalClockProgram,Program.comp_run,projectSecond_run,mapFramedList_run]
  exact List.map_const'

def stepAtTick : Program ((Input_fieldedCheckerboardTrace R × List Unit) × (ℕ × Unit)) FieldedCheckerboardStep
    (prodBitEncoding (Context_fieldedCheckerboardTrace R) Tick) fieldedCheckerboardStepBits := by
  let seen := projectFirst (Context_fieldedCheckerboardTrace R) Tick
  let input := (projectFirst (fieldedEvenEdgefulInputBits R) Clock).comp seen
  let clock := (projectSecond (fieldedEvenEdgefulInputBits R) Clock).comp seen
  let index := (projectFirst N_fieldedCheckerboardTrace unitBitEncoding).comp (projectSecond (Context_fieldedCheckerboardTrace R) Tick)
  let used := (takeFramedList unitBitEncoding).comp (index.fanout clock)
  exact (fieldedEvenCheckerboardStepProgram R).comp (input.fanout used)

private theorem stepAtTick_run (input : Input_fieldedCheckerboardTrace R) (clock : List Unit) (i : ℕ) :
    (stepAtTick R).run ((input,clock),(i,())) =
      (fieldedEvenCheckerboardStepProgram R).run (input,clock.take i) := by
  simp only [stepAtTick,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,takeFramedList_run]

/-- Compile the physical transitions from the original marked graph.
The index of each row is its original step number. -/
def fieldedEvenCheckerboardTraceProgram :
    Program (Input_fieldedCheckerboardTrace R) (List FieldedCheckerboardStep) (fieldedEvenEdgefulInputBits R) Steps :=
  (indexedRetainedWordRow (stepAtTick R)).comp
    (((Program.identity (fieldedEvenEdgefulInputBits R)).fanout (physicalClockProgram R)).fanout
      (physicalClockProgram R))

/-- The trace lists, for each `i` below the move count, the checkerboard step at a clock of length
    `i`. -/
theorem fieldedEvenCheckerboardTraceProgram_exact (input : Input_fieldedCheckerboardTrace R) :
    (fieldedEvenCheckerboardTraceProgram R).run input =
      (List.range (moveCount R input)).map (fun i =>
        (fieldedEvenCheckerboardStepProgram R).run (input,List.replicate i ())) := by
  simp only [fieldedEvenCheckerboardTraceProgram,Program.comp_run,Program.fanout_run,Program.identity_run,
    indexedRetainedWordRow_run,physicalClockProgram_exact]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have before : i ≤ moveCount R input := by
      simp only [List.length_mapIdx,List.length_replicate] at hi
      exact hi.le
    simp only [List.getElem_mapIdx,List.getElem_replicate,List.getElem_map,List.getElem_range,
      stepAtTick_run,List.take_replicate,min_eq_left before]

/-- For a plane input, the checkerboard trace has one step per four darts of the public block-face
    map. -/
theorem fieldedEvenCheckerboardTraceProgram_length (input : Input_fieldedCheckerboardTrace R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane) :
    ((fieldedEvenCheckerboardTraceProgram R).run input).length =
      (publicBlockFaceMap input.val.val.graph).dartCount / 4 := by
  rw [fieldedEvenCheckerboardTraceProgram_exact,List.length_map,List.length_range]
  exact (fieldedEvenCheckerboardScheduleProgram_terminates R input plane).2

private theorem trace_get (input : Input_fieldedCheckerboardTrace R) (i : ℕ)
    (active : i < ((fieldedEvenCheckerboardTraceProgram R).run input).length) :
    List.get ((fieldedEvenCheckerboardTraceProgram R).run input) ⟨i,active⟩ =
      (fieldedEvenCheckerboardStepProgram R).run (input,List.replicate i ()) := by
  simp only [fieldedEvenCheckerboardTraceProgram_exact,List.get_eq_getElem,List.getElem_map,List.getElem_range]

/-- At every two consecutive printed steps, the next prefix is
exactly the result of the preceding transition. -/
theorem fieldedEvenCheckerboardTraceProgram_successors (input : Input_fieldedCheckerboardTrace R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane)
    {i : ℕ} (before : i+1 < ((fieldedEvenCheckerboardTraceProgram R).run input).length) :
    let printed : List FieldedCheckerboardStep := (fieldedEvenCheckerboardTraceProgram R).run input
    (List.get printed ⟨i,(Nat.lt_succ_self i).trans before⟩).2.2 = (List.get printed ⟨i+1,before⟩).1.1 := by
  dsimp only
  have active : i+1 < (publicBlockFaceMap input.val.val.graph).dartCount / 4 := by
    simpa only [fieldedEvenCheckerboardTraceProgram_length R input plane] using before
  have within : i+1 ≤ (publicBlockFaceMap input.val.val.graph).dartCount := by omega
  simp only [trace_get]
  rw [fieldedEvenCheckerboardStepProgram_exact R input _ (by simpa using Nat.le_of_succ_le within),
    fieldedEvenCheckerboardStepProgram_exact R input _ (by simpa using within),List.replicate_add,List.replicate_one]

private theorem history_after_le (state : NumericCheckerboardScheduleState) (ticks : List Unit) :
    (stateAfter numericCheckerboardScheduleTickProgram.run state ticks).2.length ≤ state.2.length+ticks.length := by
  induction ticks generalizing state with
  | nil => simp
  | cons tick rest ih =>
    let next := numericCheckerboardScheduleTickProgram.run (state,tick)
    change (stateAfter numericCheckerboardScheduleTickProgram.run next rest).2.length ≤ _
    have addsAtMostOne : next.2.length ≤ state.2.length+1 := by
      dsimp only [next]
      rw [numericCheckerboardScheduleTickProgram_run]
      split <;> simp [numericCheckerboardScheduleAdvance]
    have bound := ih next
    simp only [List.length_cons]
    omega

private theorem remains_terminal (state : NumericCheckerboardScheduleState)
    (empty : state.1.2.1.1 = []) (ticks : List Unit) :
    stateAfter numericCheckerboardScheduleTickProgram.run state ticks = state := by
  induction ticks with
  | nil => rfl
  | cons tick rest ih =>
    change stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleTickProgram.run (state,tick)) rest = _
    rw [numericCheckerboardScheduleTickProgram_empty state empty tick]
    exact ih

private theorem full_schedule_reads (input : Input_fieldedCheckerboardTrace R) :
    let map := publicBlockFaceMap input.val.val.graph
    (fieldedEvenCheckerboardScheduleProgram R).run input =
      fieldedEvenCheckerboardSchedulePrefix R input (List.replicate map.dartCount ()) := by
  let map := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  rw [fieldedEvenCheckerboardScheduleProgram_exact]
  change numericCheckerboardScheduleProgram.run (map.checkerboardMoveRows,seeded.seed.val.val) = _
  rw [numericCheckerboardScheduleProgram_exact _ _ (numericCheckerboardScheduleInputBound_mapCode map seeded.seed.val)]
  simp only [numericSuccessorTable_length]
  rfl

/-- Every printed step has a live plane-map witness, with the
origin map and the selected physical move at its own addresses. -/
theorem fieldedEvenCheckerboardTraceProgram_selects (input : Input_fieldedCheckerboardTrace R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane)
    (i : ℕ) (active : i < ((fieldedEvenCheckerboardTraceProgram R).run input).length) :
    let original := publicBlockFaceMap input.val.val.graph
    let printed : List FieldedCheckerboardStep := (fieldedEvenCheckerboardTraceProgram R).run input
    let step := List.get printed ⟨i,active⟩
    ∃ (current : MapCode) (currentPlane : current.IsPlane)
      (root : Fin current.dartCount) (origin : Fin current.dartCount → Fin original.dartCount)
      (colour : (current.componentPermutationSystem currentPlane.1).CheckerboardColouring)
      (dart : Fin current.dartCount) (tag : Fin 5),
      step.1.1.1.2.1 = current.checkerboardMoveRows ∧ root.val = step.1.1.1.2.2 ∧
      original.CheckerboardForestRead plane.1 step.1.1 current currentPlane.1 origin ∧
      step.2.1 = some (tag,dart.val,(origin dart).val) ∧
      (current.componentPermutationSystem currentPlane.1).PhysicalMoveAt colour root dart tag := by
  let original := publicBlockFaceMap input.val.val.graph
  let used := List.replicate i ()
  let remaining := List.replicate (original.dartCount-i) ()
  let old := fieldedEvenCheckerboardSchedulePrefix R input used
  have count := (fieldedEvenCheckerboardScheduleProgram_terminates R input plane).2
  have before : i < moveCount R input := by
    simpa only [fieldedEvenCheckerboardTraceProgram_exact,List.length_map,List.length_range] using active
  have fits : i ≤ original.dartCount := by
    change moveCount R input = original.dartCount / 4 at count
    omega
  have split : List.replicate original.dartCount () = used ++ remaining := by
    rw [← List.replicate_add,Nat.add_sub_of_le fits]
  have live : old.1.2.1.1 ≠ [] := by
    intro empty
    have terminal : (fieldedEvenCheckerboardScheduleProgram R).run input = old := by
      rw [full_schedule_reads,show List.replicate (publicBlockFaceMap input.val.val.graph).dartCount () = _ from split]
      unfold old fieldedEvenCheckerboardSchedulePrefix
      rw [stateAfter_append]
      exact remains_terminal _ empty remaining
    have oldCount : old.2.length ≤ i := by
      unfold old fieldedEvenCheckerboardSchedulePrefix
      exact history_after_le _ used |>.trans (by simp [numericCheckerboardScheduleInitial,used])
    exact before.not_ge ((congrArg (fun state : NumericCheckerboardScheduleState => state.2.length) terminal).le.trans oldCount)
  rcases fieldedEvenCheckerboardSchedulePrefix_tracks R input plane used remaining split with empty | present
  · exact (live empty.1).elim
  obtain ⟨current,currentPlane,root,_,origin,rows,rootRead,read,_⟩ := present
  have fitsUsed : used.length ≤ original.dartCount := by simpa only [used,List.length_replicate] using fits
  obtain ⟨colour,dart,tag,chosen,legal⟩ := fieldedEvenCheckerboardStepProgram_selects R input used plane
    fitsUsed currentPlane origin rows read root rootRead
  dsimp only
  rw [trace_get R input i active]
  refine ⟨current,currentPlane,root,origin,colour,dart,tag,?_,?_,?_,chosen,legal⟩
  all_goals
    rw [fieldedEvenCheckerboardStepProgram_exact R input used fitsUsed]
    dsimp only
    assumption

/-- The clock paid by the printed transitions reaches the same
terminal state as the full original schedule. -/
theorem fieldedEvenCheckerboardTraceProgram_terminal (input : Input_fieldedCheckerboardTrace R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane) :
    let printed := (fieldedEvenCheckerboardTraceProgram R).run input
    fieldedEvenCheckerboardSchedulePrefix R input (List.replicate printed.length ()) =
      (fieldedEvenCheckerboardScheduleProgram R).run input := by
  let original := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  dsimp only
  rw [fieldedEvenCheckerboardTraceProgram_length R input plane,fieldedEvenCheckerboardScheduleProgram_exact]
  exact original.numericCheckerboardSchedule_minimalClock plane
    (publicBlockCheckerboardColouring input.val.val.graph plane.1 seeded.success) seeded.seed.val

end SymPlGH.Record
