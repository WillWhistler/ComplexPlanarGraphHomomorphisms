module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackDescending
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackAdjacent
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalPinnedScanner

/-!
# Depth and return-slot capacity of an aligned type-search stack

The root call has an empty prefix and each pushed child adds one
value. Consequently a nonempty stack has length one more than its
top prefix. An active parent's returned rows occupy fewer than `d`
slots because the scanner's distinct next values include the active
child. These facts discharge the size side conditions of the costed
push and return programs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- The current call depth is exactly one more than the top prefix
length. The empty stack satisfies the invariant vacuously. -/
def IsDepthExactPhysicalTypeStack
    {d : ℕ}
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  match stack with
  | [] => True
  | top :: _ =>
      stack.length = top.2.1.length + 1

/-- Entering a stack frame does not change its prefix or depth. -/
theorem physicalTypeStackEnterProgram_preserves_depthExact
    {d : ℕ}
    (stack : List (PhysicalTypeStackFrame d))
    (scanned : List (Fin d))
    (hdepth : IsDepthExactPhysicalTypeStack
      stack) :
    IsDepthExactPhysicalTypeStack
      ((physicalTypeStackEnterProgram d).run
        (stack, scanned)) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackEnterProgram_run,
        IsDepthExactPhysicalTypeStack]
  | cons top rest =>
      simpa [physicalTypeStackEnterProgram_run,
        IsDepthExactPhysicalTypeStack,
        physicalTypeStackEnteredFrame]
        using hdepth

/-- Pushing one pending child preserves depth exactness; the new
child prefix and the stack both gain one unit. -/
theorem physicalTypeStackScheduleChildProgram_preserves_depthExact
    {d : ℕ} (default : Fin d)
    (stack : List (PhysicalTypeStackFrame d))
    (hdepth : IsDepthExactPhysicalTypeStack
      stack) :
    IsDepthExactPhysicalTypeStack
      ((physicalTypeStackScheduleChildProgram
        d default).run stack).2 := by
  cases stack with
  | nil =>
      simp [physicalTypeStackScheduleChildProgram_run,
        IsDepthExactPhysicalTypeStack]
  | cons top rest =>
      cases hpending : top.2.2.1 with
      | nil =>
          simpa [physicalTypeStackScheduleChildProgram_run,
            hpending] using hdepth
      | cons value remaining =>
          simp only
            [physicalTypeStackScheduleChildProgram_run,
              hpending,
              IsDepthExactPhysicalTypeStack,
              freshPhysicalTypeChild,
              List.length_cons,
              List.length_append,
              List.length_nil]
            at hdepth ⊢
          omega

/-- Popping an aligned current call restores the exact depth of
its parent; returning a row changes no prefix. -/
theorem physicalTypeStackPopReturnProgram_preserves_depthExact
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (top :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (top :: rest))
    (row : List (Fin d)) :
    IsDepthExactPhysicalTypeStack
      ((physicalTypeStackPopReturnProgram
        d).run (top :: rest, row)) := by
  cases rest with
  | nil =>
      simp [physicalTypeStackPopReturnProgram_run,
        physicalTypeStackReturnProgram_run,
        IsDepthExactPhysicalTypeStack]
  | cons parent tail =>
      have hparentLength :=
        alignedPhysicalTypeStack_adjacent_length
          support label nextValues top
          parent tail haligned
      simp only [physicalTypeStackPopReturnProgram_run,
        physicalTypeStackReturnProgram_run,
        List.drop_one, List.tail_cons,
        IsDepthExactPhysicalTypeStack,
        physicalTypeStackFrameWithReturned,
        List.length_cons] at hdepth ⊢
      omega

/-- Nonterminal finalization is a pop-and-return, so its stack
retains exact depth. -/
theorem physicalTypeStackFinalizeProgram_preserves_depthExact
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (top :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (top :: rest))
    (cache : List (List (List (Fin d)))) :
    IsDepthExactPhysicalTypeStack
      ((physicalTypeStackFinalizeProgram
        d).run (top :: rest, cache)).2.1 := by
  simpa [physicalTypeStackFinalizeProgram_run,
    physicalTypeStackPopReturnProgram_run]
    using
      physicalTypeStackPopReturnProgram_preserves_depthExact
        support label nextValues top
        rest haligned hdepth
        ((typeUnionProgram d).run
          top.2.2.2)

/-- Exact depth plus a nonterminal top prefix leaves a stack slot
for scheduling one child. -/
theorem depthExactPhysicalTypeStack_room_for_child
    {d n : ℕ}
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hdepth : IsDepthExactPhysicalTypeStack
      (top :: rest))
    (hprefix : top.2.1.length < n) :
    (top :: rest).length ≤ n := by
  simp only [IsDepthExactPhysicalTypeStack] at hdepth
  omega

/-- When an aligned active child returns, the parent has one free
row slot among the at most `d` distinct next values. -/
theorem alignedPhysicalTypeStack_parent_room
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (child :: parent :: rest))
    (hnextNodup :
      (nextValues parent.2.1).Nodup) :
    parent.2.2.2.length < d := by
  have hparent : IsAlignedPhysicalTypeFrame
      support label nextValues
        (some child.2.1) parent :=
    haligned.2.1
  have hentered : parent.1 = true := by
    cases h : parent.1 with
    | true => rfl
    | false =>
        simp [IsAlignedPhysicalTypeFrame,
          h] at hparent
  simp only [IsAlignedPhysicalTypeFrame,
    hentered, ↓reduceIte] at hparent
  obtain ⟨processed, activeValues,
    hcount, hactive, hnext, _⟩ :=
    hparent
  obtain ⟨value, _, hvalues⟩ :=
    activePhysicalChild_some_value
      parent.2.1 child.2.1
      activeValues hactive
  have hscannerCount :
      (nextValues parent.2.1).length ≤ d := by
    simpa using hnextNodup.length_le_card
  rw [hnext, hvalues] at hscannerCount
  simp only [List.length_append,
    List.length_singleton] at hscannerCount
  omega

/-- The actual source-paid pinned scanner is duplicate-free, so an
active aligned parent always has room for one returned child row. -/
theorem alignedPhysicalTypeStack_parent_room_of_frame
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (child parent : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (child :: parent :: rest)) :
    parent.2.2.2.length < d :=
  alignedPhysicalTypeStack_parent_room
    support label _ child parent rest haligned
      (physicalPinnedNextValuesProgram_nodup
        d default operation markers rows
          parent.2.1)

end SymPlGH.Problem.CaiChen
