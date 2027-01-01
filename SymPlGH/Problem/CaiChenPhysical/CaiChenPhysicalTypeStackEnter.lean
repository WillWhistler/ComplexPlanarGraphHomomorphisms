module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackScheduleChild

/-!
# Source-paid entry into a nonterminal type-search frame

On a nonterminal cache miss the controller records the supported
next-domain values supplied by the pinned-frame scanner and marks the
current frame as entered. This program only performs that physical
stack update; the query and scanner remain separate costed clients.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackEnter (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackEnter (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackEnter d)
abbrev Rows_caiChenPhysicalTypeStackEnter (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackEnter d)
abbrev CaiChenPhysicalTypeStackEnter.Stack (d : ℕ) := physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackEnter
abbrev CaiChenPhysicalTypeStackEnter.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev Input_caiChenPhysicalTypeStackEnter (d : ℕ) :=
  prodBitEncoding (Stack d) (Row_caiChenPhysicalTypeStackEnter d)

/-- Top frame after entering a nonterminal cache miss. -/
def physicalTypeStackEnteredFrame
    {d : ℕ} (frame : PhysicalTypeStackFrame d)
    (nextValues : List (Fin d)) :
    PhysicalTypeStackFrame d :=
  (true, (frame.2.1, (nextValues, [])))

/-- Replace the top frame by its entered form, with source-supplied
pending next values. An empty stack remains empty. -/
noncomputable def physicalTypeStackEnterProgram
    (d : ℕ) :
    Program
      (List (PhysicalTypeStackFrame d) ×
        List (Fin d))
      (List (PhysicalTypeStackFrame d))
      (Input_caiChenPhysicalTypeStackEnter d) (Stack d) := by
  let In := Input_caiChenPhysicalTypeStackEnter d
  let S := Stack d
  let R := Row_caiChenPhysicalTypeStackEnter d
  let Fr := Frame d
  let P := prodBitEncoding R
    (prodBitEncoding R (Rows_caiChenPhysicalTypeStackEnter d))
  let Tail := prodBitEncoding R (Rows_caiChenPhysicalTypeStackEnter d)
  let stack : Program _ _ In S :=
    projectFirst S R
  let pending : Program _ _ In R :=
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
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In P :=
    (projectSecond boolBitEncoding P).comp top
  let pre : Program _ (List (Fin d)) In R :=
    (projectFirst R Tail).comp fields
  let entered : Program _ Bool In
      boolBitEncoding :=
    constant In boolBitEncoding true
  let noChildren : Program _
      (List (List (Fin d)))
      In (Rows_caiChenPhysicalTypeStackEnter d) :=
    constant In (Rows_caiChenPhysicalTypeStackEnter d) []
  let updatedFrame : Program _
      (PhysicalTypeStackFrame d) In Fr :=
    entered.fanout
      (pre.fanout
        (pending.fanout noChildren))
  let front : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (singletonFramedList Fr).comp
      updatedFrame
  let rest : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (dropFirstFramedList Fr).comp stack
  let replaced : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    (appendFramedList Fr).comp
      (front.fanout rest)
  let empty : Program _
      (List (PhysicalTypeStackFrame d))
      In S :=
    constant In S []
  exact (selectByBool S).comp
    (isParent.fanout (replaced.fanout empty))

/-- The enter program marks the top frame as entered with the given next values. -/
@[simp] theorem physicalTypeStackEnterProgram_run
    (d : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (nextValues : List (Fin d)) :
    (physicalTypeStackEnterProgram d).run
      (stack, nextValues) =
      match stack with
      | [] => []
      | frame :: rest =>
          physicalTypeStackEnteredFrame
            frame nextValues :: rest := by
  cases stack with
  | nil => simp [physicalTypeStackEnterProgram]
  | cons frame rest =>
      simp [physicalTypeStackEnterProgram,
        physicalTypeStackEnteredFrame]

/-- Entering a nonterminal miss preserves the bounded stack
invariant when the scanner returns a duplicate-free value row. -/
theorem physicalTypeStackEnterProgram_preserves_bounded
    (d n : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (nextValues : List (Fin d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack)
    (hnext : nextValues.Nodup) :
    IsBoundedPhysicalTypeStack d n
      ((physicalTypeStackEnterProgram d).run
        (stack, nextValues)) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackEnterProgram_run,
        IsBoundedPhysicalTypeStack]
  | cons top rest =>
      have htop := hstack.2 top
        (by simp)
      rw [physicalTypeStackEnterProgram_run]
      constructor
      · simpa only [List.length_cons] using
          hstack.1
      · intro frame hframe
        rcases List.mem_cons.mp hframe with
          hnew | hold
        · subst frame
          change top.2.1.length ≤ n ∧
            nextValues.Nodup ∧
            ([] : List (List (Fin d))).length ≤ d ∧
            ∀ child ∈ ([] :
              List (List (Fin d))), child.Nodup
          exact ⟨htop.1, hnext,
            Nat.zero_le d, by simp⟩
        · exact hstack.2 frame
            (by simp [hold])

end SymPlGH.Problem.CaiChen
