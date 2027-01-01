module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackBounds
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid child return into a physical type-search stack

When a child call returns a type row, the depth-first controller
appends that row to the parent frame's list of returned child types.
The program below performs the update through physical framed-list
operations. An empty parent stack stays empty, representing the
return from the root call.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackReturn (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackReturn (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackReturn d)
abbrev Rows_caiChenPhysicalTypeStackReturn (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackReturn d)
abbrev CaiChenPhysicalTypeStackReturn.Stack (d : ℕ) := physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackReturn
abbrev CaiChenPhysicalTypeStackReturn.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev Input_caiChenPhysicalTypeStackReturn (d : ℕ) :=
  prodBitEncoding (Stack d) (Row_caiChenPhysicalTypeStackReturn d)

/-- The new top frame after receiving one child type row. -/
def physicalTypeStackFrameWithReturned
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (row : List (Fin d)) :
    PhysicalTypeStackFrame d :=
  (frame.1,
    (frame.2.1,
      (frame.2.2.1,
        frame.2.2.2 ++ [row])))

/-- Append a returned child row to the first physical parent frame,
or keep an empty stack empty after the root call returns. -/
noncomputable def physicalTypeStackReturnProgram
    (d : ℕ) :
    Program
      (List (PhysicalTypeStackFrame d) ×
        List (Fin d))
      (List (PhysicalTypeStackFrame d))
      (Input_caiChenPhysicalTypeStackReturn d) (Stack d) := by
  let In := Input_caiChenPhysicalTypeStackReturn d
  let S := Stack d
  let R := Row_caiChenPhysicalTypeStackReturn d
  let Fr := Frame d
  let P := prodBitEncoding R
    (prodBitEncoding R (Rows_caiChenPhysicalTypeStackReturn d))
  let Tail := prodBitEncoding R (Rows_caiChenPhysicalTypeStackReturn d)
  let stack : Program _ _ In S :=
    projectFirst S R
  let row : Program _ _ In R :=
    projectSecond S R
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
  let entered : Program _ Bool In
      boolBitEncoding :=
    (projectFirst boolBitEncoding P).comp top
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In P :=
    (projectSecond boolBitEncoding P).comp top
  let pre : Program _ (List (Fin d)) In R :=
    (projectFirst R Tail).comp fields
  let tailFields : Program _
      (List (Fin d) × List (List (Fin d)))
      In Tail :=
    (projectSecond R Tail).comp fields
  let remaining : Program _
      (List (Fin d)) In R :=
    (projectFirst R (Rows_caiChenPhysicalTypeStackReturn d)).comp
      tailFields
  let returned : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalTypeStackReturn d) :=
    (projectSecond R (Rows_caiChenPhysicalTypeStackReturn d)).comp
      tailFields
  let newReturned : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalTypeStackReturn d) :=
    (appendSingletonFramedList R).comp
      (returned.fanout row)
  let updatedFrame : Program _
      (PhysicalTypeStackFrame d) In Fr :=
    entered.fanout
      (pre.fanout
        (remaining.fanout newReturned))
  let front : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (singletonFramedList Fr).comp
      updatedFrame
  let rest : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (dropFirstFramedList Fr).comp stack
  let pushed : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (appendFramedList Fr).comp
      (front.fanout rest)
  let empty : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    constant In S []
  exact (selectByBool S).comp
    (isParent.fanout (pushed.fanout empty))

/-- The return program records a child's row in the parent frame. -/
@[simp] theorem physicalTypeStackReturnProgram_run
    (d : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d)) :
    (physicalTypeStackReturnProgram d).run
      (stack, row) =
      match stack with
      | [] => []
      | frame :: rest =>
          physicalTypeStackFrameWithReturned
            frame row :: rest := by
  cases stack with
  | nil => simp [physicalTypeStackReturnProgram]
  | cons frame rest =>
      simp [physicalTypeStackReturnProgram,
        physicalTypeStackFrameWithReturned]

/-- Returning one duplicate-free child type keeps the parent frame
within the fixed-domain row and prefix bounds, provided it had room
for one more child return. -/
theorem physicalTypeStackFrameWithReturned_bounded
    (d n : ℕ)
    (frame : PhysicalTypeStackFrame d)
    (row : List (Fin d))
    (hprefix : frame.2.1.length ≤ n)
    (hremaining : frame.2.2.1.Nodup)
    (hchildrenCount : frame.2.2.2.length < d)
    (hchildren : ∀ child ∈ frame.2.2.2,
      child.Nodup)
    (hrow : row.Nodup) :
    let updated :=
      physicalTypeStackFrameWithReturned
        frame row
    updated.2.1.length ≤ n ∧
      updated.2.2.1.Nodup ∧
      updated.2.2.2.length ≤ d ∧
      ∀ child ∈ updated.2.2.2,
        child.Nodup := by
  dsimp [physicalTypeStackFrameWithReturned]
  refine ⟨hprefix, hremaining, ?_, ?_⟩
  · simp only [List.length_append,
      List.length_singleton]
    omega
  · intro child hchild
    rcases List.mem_append.mp hchild with
      hold | hnew
    · exact hchildren child hold
    · have heq : child = row := by
        simpa only [List.mem_singleton] using
          hnew
      subst child
      exact hrow

/-- The costed return operation preserves the stack-size invariant.
The capacity premise is local to the parent currently at the top;
the scheduler obtains it from its duplicate-free pending-value list. -/
theorem physicalTypeStackReturnProgram_preserves_bounded
    (d n : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack)
    (hrow : row.Nodup)
    (hroom : ∀ frame rest,
      stack = frame :: rest →
        frame.2.2.2.length < d) :
    IsBoundedPhysicalTypeStack d n
      ((physicalTypeStackReturnProgram d).run
        (stack, row)) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackReturnProgram_run,
        IsBoundedPhysicalTypeStack]
  | cons top rest =>
      have htop := hstack.2 top
        (by simp)
      obtain ⟨hprefix, hremaining,
        hchildrenCount, hchildren⟩ := htop
      have htopNew :=
        physicalTypeStackFrameWithReturned_bounded
          d n top row hprefix hremaining
            (hroom top rest rfl) hchildren
              hrow
      rw [physicalTypeStackReturnProgram_run]
      constructor
      · simpa only [List.length_cons] using
          hstack.1
      · intro frame hframe
        rcases List.mem_cons.mp hframe with
          hnew | hold
        · subst frame
          exact htopNew
        · exact hstack.2 frame
            (by simp [hold])

end SymPlGH.Problem.CaiChen
