module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFinalizeExact
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackScheduleChild

/-!
# Costed controller step for an entered type-search frame

An entered frame either has a pending next value, in which case the
controller schedules that child, or has exhausted its pending list,
in which case it finalizes the frame and records the returned type
row. The decision reads the physical pending-list constructor tag.
The entire action is one standard-TM2 program over the physical
stack, cache, and last-returned row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeEnteredStep (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeEnteredStep (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeEnteredStep d)
abbrev Rows_caiChenPhysicalTypeEnteredStep (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeEnteredStep d)
abbrev CaiChenPhysicalTypeEnteredStep.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeEnteredStep d)
open CaiChenPhysicalTypeEnteredStep
abbrev CaiChenPhysicalTypeEnteredStep.Stack (d : ℕ) := physicalTypeStackEncoding d
abbrev CaiChenPhysicalTypeEnteredStep.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev CaiChenPhysicalTypeEnteredStep.StackCache (d : ℕ) :=
  prodBitEncoding (Stack d) (Cache d)

/-- Physical mutable state for the depth-first type-discovery
controller. The last row is the root answer once the stack empties. -/
abbrev PhysicalTypeSearchState (d : ℕ) :=
  (List (PhysicalTypeStackFrame d) ×
    List (List (List (Fin d)))) ×
      List (Fin d)

/-- Direct encoding of the physical controller state. -/
abbrev physicalTypeSearchStateEncoding
    (d : ℕ) :
    BitEncoding (PhysicalTypeSearchState d) :=
  prodBitEncoding (StackCache d) (Row_caiChenPhysicalTypeEnteredStep d)

/-- On a nonempty stack, consume and push the next pending child,
or finalize the exhausted top frame. An empty stack is unchanged. -/
noncomputable def physicalTypeEnteredStepProgram
    (d : ℕ) (default : Fin d) :
    Program
      (PhysicalTypeSearchState d)
      (PhysicalTypeSearchState d)
      (physicalTypeSearchStateEncoding d)
      (physicalTypeSearchStateEncoding d) := by
  let S := physicalTypeSearchStateEncoding d
  let SC := StackCache d
  let T := Stack d
  let C := Cache d
  let R := Row_caiChenPhysicalTypeEnteredStep d
  let Fr := Frame d
  let fieldsEncoding :=
    prodBitEncoding R
      (prodBitEncoding R (Rows_caiChenPhysicalTypeEnteredStep d))
  let stackCache : Program _ _ S SC :=
    projectFirst SC R
  let stack : Program _
      (List (PhysicalTypeStackFrame d))
      S T :=
    (projectFirst T C).comp stackCache
  let cache : Program _
      (List (List (List (Fin d))))
      S C :=
    (projectSecond T C).comp stackCache
  let last : Program _
      (List (Fin d)) S R :=
    projectSecond SC R
  let zero : Program _ ℕ S natBitEncoding :=
    constant S natBitEncoding 0
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d))
      S (optionBitEncoding Fr) :=
    (selectOptionalFramedList Fr).comp
      (zero.fanout stack)
  let hasTop : Program _ Bool S
      boolBitEncoding :=
    (optionIsSome Fr).comp topOption
  let top : Program _
      (PhysicalTypeStackFrame d)
      S Fr :=
    (optionGetD Fr
      (false, ([], ([], [])))).comp
        topOption
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      S fieldsEncoding :=
    (projectSecond boolBitEncoding
      fieldsEncoding).comp top
  let tailFields : Program _
      (List (Fin d) × List (List (Fin d)))
      S (prodBitEncoding R (Rows_caiChenPhysicalTypeEnteredStep d)) :=
    (projectSecond R
      (prodBitEncoding R (Rows_caiChenPhysicalTypeEnteredStep d))).comp
        fields
  let pending : Program _
      (List (Fin d)) S R :=
    (projectFirst R (Rows_caiChenPhysicalTypeEnteredStep d)).comp
      tailFields
  let nextOption : Program _
      (Option (Fin d)) S
      (optionBitEncoding (F_caiChenPhysicalTypeEnteredStep d)) :=
    (selectOptionalFramedList
      (F_caiChenPhysicalTypeEnteredStep d)).comp
        (zero.fanout pending)
  let hasPending : Program _ Bool S
      boolBitEncoding :=
    (optionIsSome (F_caiChenPhysicalTypeEnteredStep d)).comp
      nextOption
  let scheduled : Program _
      (Option (Fin d) ×
        List (PhysicalTypeStackFrame d))
      S (prodBitEncoding
        (optionBitEncoding (F_caiChenPhysicalTypeEnteredStep d)) T) :=
    (physicalTypeStackScheduleChildProgram
      d default).comp stack
  let scheduledStack : Program _
      (List (PhysicalTypeStackFrame d))
      S T :=
    (projectSecond
      (optionBitEncoding (F_caiChenPhysicalTypeEnteredStep d)) T).comp
        scheduled
  let scheduledState : Program _ _ S S :=
    (scheduledStack.fanout cache).fanout
      last
  let finalized : Program _
      (List (Fin d) ×
        (List (PhysicalTypeStackFrame d) ×
          List (List (List (Fin d)))))
      S (prodBitEncoding R SC) :=
    (physicalTypeStackFinalizeProgram
      d).comp stackCache
  let finalRow : Program _
      (List (Fin d)) S R :=
    (projectFirst R SC).comp finalized
  let finalStackCache : Program _
      (List (PhysicalTypeStackFrame d) ×
        List (List (List (Fin d))))
      S SC :=
    (projectSecond R SC).comp finalized
  let finalizedState : Program _ _ S S :=
    finalStackCache.fanout finalRow
  let chosen : Program _ _ S S :=
    (selectByBool S).comp
      (hasPending.fanout
        (scheduledState.fanout
          finalizedState))
  let identity : Program _ _ S S :=
    Program.identity S
  exact (selectByBool S).comp
    (hasTop.fanout
      (chosen.fanout identity))

/-- On an empty stack the entered step leaves the cache and returns the last row. -/
@[simp] theorem physicalTypeEnteredStepProgram_run_empty
    (d : ℕ) (default : Fin d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    (physicalTypeEnteredStepProgram
      d default).run
        (([], cache), lastRow) =
      (([], cache), lastRow) := by
  simp [physicalTypeEnteredStepProgram]

/-- On a frame with a pending value the entered step schedules that child. -/
@[simp] theorem physicalTypeEnteredStepProgram_run_pending
    (d : ℕ) (default : Fin d)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (value : Fin d)
    (remaining : List (Fin d))
    (hpending : frame.2.2.1 =
      value :: remaining)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    (physicalTypeEnteredStepProgram
      d default).run
        ((frame :: rest, cache),
          lastRow) =
      ((((physicalTypeStackScheduleChildProgram
        d default).run
          (frame :: rest)).2, cache),
        lastRow) := by
  simp [physicalTypeEnteredStepProgram,
    hpending]

/-- On a frame with no pending value the entered step finalizes the frame. -/
@[simp] theorem physicalTypeEnteredStepProgram_run_final
    (d : ℕ) (default : Fin d)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hpending : frame.2.2.1 = [])
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    (physicalTypeEnteredStepProgram
      d default).run
        ((frame :: rest, cache),
          lastRow) =
      let result :=
        (physicalTypeStackFinalizeProgram
          d).run (frame :: rest, cache)
      (result.2, result.1) := by
  simp [physicalTypeEnteredStepProgram,
    hpending]

end SymPlGH.Problem.CaiChen
