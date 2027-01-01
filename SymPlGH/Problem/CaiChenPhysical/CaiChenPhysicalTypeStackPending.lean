module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackPush

/-!
# Source-paid pending-value consumption in a type-search stack

Before pushing a child, the depth-first controller removes one
pending domain value from the parent frame. The first value, if any,
is returned explicitly; the physical parent frame retains the rest.
The same machine is total on an empty stack or an empty pending list.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackPending (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackPending (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackPending d)
abbrev Rows_caiChenPhysicalTypeStackPending (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackPending d)
abbrev CaiChenPhysicalTypeStackPending.Stack (d : ℕ) := physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackPending
abbrev CaiChenPhysicalTypeStackPending.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev Output_caiChenPhysicalTypeStackPending (d : ℕ) :=
  prodBitEncoding (optionBitEncoding (F_caiChenPhysicalTypeStackPending d))
    (Stack d)

/-- Replace one parent frame's pending row by its tail. -/
def physicalTypeStackFrameAfterPending
    {d : ℕ} (frame : PhysicalTypeStackFrame d) :
    PhysicalTypeStackFrame d :=
  (frame.1,
    (frame.2.1,
      (frame.2.2.1.drop 1,
        frame.2.2.2)))

/-- Consume the first pending value of the top frame, returning both
the optional value and the updated physical stack. -/
noncomputable def physicalTypeStackPendingProgram
    (d : ℕ) :
    Program
      (List (PhysicalTypeStackFrame d))
      (Option (Fin d) ×
        List (PhysicalTypeStackFrame d))
      (Stack d) (Output_caiChenPhysicalTypeStackPending d) := by
  let S := Stack d
  let R := Row_caiChenPhysicalTypeStackPending d
  let Fr := Frame d
  let P := prodBitEncoding R
    (prodBitEncoding R (Rows_caiChenPhysicalTypeStackPending d))
  let Tail := prodBitEncoding R (Rows_caiChenPhysicalTypeStackPending d)
  let zero : Program _ ℕ S natBitEncoding :=
    constant S natBitEncoding 0
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d))
      S (optionBitEncoding Fr) :=
    (selectOptionalFramedList Fr).comp
      (zero.fanout (Program.identity S))
  let isParent : Program _ Bool S
      boolBitEncoding :=
    (optionIsSome Fr).comp topOption
  let top : Program _
      (PhysicalTypeStackFrame d) S Fr :=
    (optionGetD Fr (false, ([], ([], [])))).comp
      topOption
  let entered : Program _ Bool S
      boolBitEncoding :=
    (projectFirst boolBitEncoding P).comp top
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      S P :=
    (projectSecond boolBitEncoding P).comp top
  let pre : Program _ (List (Fin d)) S R :=
    (projectFirst R Tail).comp fields
  let tailFields : Program _
      (List (Fin d) × List (List (Fin d)))
      S Tail :=
    (projectSecond R Tail).comp fields
  let pending : Program _
      (List (Fin d)) S R :=
    (projectFirst R (Rows_caiChenPhysicalTypeStackPending d)).comp
      tailFields
  let returned : Program _
      (List (List (Fin d))) S (Rows_caiChenPhysicalTypeStackPending d) :=
    (projectSecond R (Rows_caiChenPhysicalTypeStackPending d)).comp
      tailFields
  let selected : Program _
      (Option (Fin d) × List (Fin d))
      S
      (prodBitEncoding
        (optionBitEncoding (F_caiChenPhysicalTypeStackPending d)) R) :=
    (selectEraseFramedList (F_caiChenPhysicalTypeStackPending d)).comp
      (zero.fanout pending)
  let value : Program _
      (Option (Fin d)) S
      (optionBitEncoding (F_caiChenPhysicalTypeStackPending d)) :=
    (projectFirst
      (optionBitEncoding (F_caiChenPhysicalTypeStackPending d)) R).comp
        selected
  let pendingRest : Program _
      (List (Fin d)) S R :=
    (projectSecond
      (optionBitEncoding (F_caiChenPhysicalTypeStackPending d)) R).comp
        selected
  let updatedFrame : Program _
      (PhysicalTypeStackFrame d) S Fr :=
    entered.fanout
      (pre.fanout
        (pendingRest.fanout returned))
  let front : Program _
      (List (PhysicalTypeStackFrame d))
      S S :=
    (singletonFramedList Fr).comp
      updatedFrame
  let rest : Program _
      (List (PhysicalTypeStackFrame d))
      S S :=
    dropFirstFramedList Fr
  let updated : Program _
      (List (PhysicalTypeStackFrame d))
      S S :=
    (appendFramedList Fr).comp
      (front.fanout rest)
  let present : Program _
      (Option (Fin d) ×
        List (PhysicalTypeStackFrame d))
      S (Output_caiChenPhysicalTypeStackPending d) :=
    value.fanout updated
  let empty : Program _
      (Option (Fin d) ×
        List (PhysicalTypeStackFrame d))
      S (Output_caiChenPhysicalTypeStackPending d) :=
    constant S (Output_caiChenPhysicalTypeStackPending d) (none, [])
  exact (selectByBool (Output_caiChenPhysicalTypeStackPending d)).comp
    (isParent.fanout
      (present.fanout empty))

/-- The pending program returns the first pending value of the top frame, if any, together with the
    stack in which that value is removed from the top frame. -/
@[simp] theorem physicalTypeStackPendingProgram_run
    (d : ℕ)
    (stack : List (PhysicalTypeStackFrame d)) :
    (physicalTypeStackPendingProgram d).run
      stack =
      match stack with
      | [] => (none, [])
      | frame :: rest =>
          (frame.2.2.1.head?,
            physicalTypeStackFrameAfterPending
              frame :: rest) := by
  cases stack with
  | nil => simp [physicalTypeStackPendingProgram]
  | cons frame rest =>
      simp [physicalTypeStackPendingProgram,
        physicalTypeStackFrameAfterPending,
        List.head?_eq_getElem?]

end SymPlGH.Problem.CaiChen
