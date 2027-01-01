module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackReturn

/-!
# Source-paid child push for the Cai–Chen discovery stack

After the parent has consumed one pending next value, the controller
pushes a fresh child frame with the extended physical prefix. This
machine performs that push by framed-list append and preserves the
stack-size envelope under explicit depth and prefix-length bounds.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackPush (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackPush (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackPush d)
abbrev Rows_caiChenPhysicalTypeStackPush (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackPush d)
abbrev CaiChenPhysicalTypeStackPush.Stack (d : ℕ) := physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackPush
abbrev CaiChenPhysicalTypeStackPush.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev Input_caiChenPhysicalTypeStackPush (d : ℕ) :=
  prodBitEncoding (Stack d) (F_caiChenPhysicalTypeStackPush d)

/-- A fresh unentered child call at one extended physical prefix. -/
def freshPhysicalTypeChild
    {d : ℕ} (pre : List (Fin d))
    (value : Fin d) :
    PhysicalTypeStackFrame d :=
  (false, (pre ++ [value], ([], [])))

/-- Push a fresh child above a present parent, after the pending
value has been removed from the parent frame. An empty stack remains
empty on malformed input. -/
noncomputable def physicalTypeStackPushProgram
    (d : ℕ) :
    Program
      (List (PhysicalTypeStackFrame d) × Fin d)
      (List (PhysicalTypeStackFrame d))
      (Input_caiChenPhysicalTypeStackPush d) (Stack d) := by
  let In := Input_caiChenPhysicalTypeStackPush d
  let S := Stack d
  let R := Row_caiChenPhysicalTypeStackPush d
  let Fr := Frame d
  let P := prodBitEncoding R
    (prodBitEncoding R (Rows_caiChenPhysicalTypeStackPush d))
  let Tail := prodBitEncoding R (Rows_caiChenPhysicalTypeStackPush d)
  let stack : Program _ _ In S :=
    projectFirst S (F_caiChenPhysicalTypeStackPush d)
  let value : Program _ _ In (F_caiChenPhysicalTypeStackPush d) :=
    projectSecond S (F_caiChenPhysicalTypeStackPush d)
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d))
      In (optionBitEncoding Fr) :=
    (selectOptionalFramedList Fr).comp
      (zero.fanout stack)
  let isParent : Program _ Bool In
      boolBitEncoding :=
    (optionIsSome Fr).comp topOption
  let top : Program _
      (PhysicalTypeStackFrame d) In Fr :=
    (optionGetD Fr (false, ([], ([], [])))).comp
      topOption
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In P :=
    (projectSecond boolBitEncoding P).comp top
  let pre : Program _ (List (Fin d)) In R :=
    (projectFirst R Tail).comp fields
  let childPre : Program _ (List (Fin d)) In R :=
    (appendSingletonFramedList (F_caiChenPhysicalTypeStackPush d)).comp
      (pre.fanout value)
  let unentered : Program _ Bool In
      boolBitEncoding :=
    constant In boolBitEncoding false
  let emptyRemaining : Program _
      (List (Fin d)) In R :=
    constant In R []
  let emptyChildren : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalTypeStackPush d) :=
    constant In (Rows_caiChenPhysicalTypeStackPush d) []
  let child : Program _
      (PhysicalTypeStackFrame d) In Fr :=
    unentered.fanout
      (childPre.fanout
        (emptyRemaining.fanout
          emptyChildren))
  let childList : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (singletonFramedList Fr).comp child
  let pushed : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (appendFramedList Fr).comp
      (childList.fanout stack)
  let empty : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    constant In S []
  exact (selectByBool S).comp
    (isParent.fanout (pushed.fanout empty))

/-- The push program leaves an empty stack empty, and on a nonempty stack pushes the fresh child of
    the top frame at `value`. -/
@[simp] theorem physicalTypeStackPushProgram_run
    (d : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (value : Fin d) :
    (physicalTypeStackPushProgram d).run
      (stack, value) =
      match stack with
      | [] => []
      | frame :: rest =>
          freshPhysicalTypeChild
            frame.2.1 value :: frame :: rest := by
  cases stack with
  | nil => simp [physicalTypeStackPushProgram]
  | cons frame rest =>
      simp [physicalTypeStackPushProgram,
        freshPhysicalTypeChild]

end SymPlGH.Problem.CaiChen
