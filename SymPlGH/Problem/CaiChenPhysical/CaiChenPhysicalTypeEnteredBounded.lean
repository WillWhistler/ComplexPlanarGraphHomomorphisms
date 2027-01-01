module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeInitialState
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCapacity

/-!
# Bounded entered-controller transitions

An entered physical frame either schedules a child or finalizes its
cache-miss result. Exact stack depth and the nonterminal entered
prefix give room to push. Alignment with the actual duplicate-free
scanner gives the parent one free return-row slot when finalizing.
No cache or type-exactness hypothesis is needed for this size step.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- The entered branch of the costed physical controller preserves
its stack-size invariant under the maintained alignment, exact-depth,
and nonterminal-entered invariants. -/
theorem physicalTypeEnteredStepProgram_preserves_bounded
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hentered : frame.1 = true)
    (hstack : IsBoundedPhysicalTypeStack
      d n (frame :: rest))
    (haligned : IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal :
      AreEnteredPhysicalFramesNonterminal
        n (frame :: rest))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    IsBoundedPhysicalTypeStack d n
      ((physicalTypeEnteredStepProgram
        d default).run
          ((frame :: rest, cache),
            lastRow)).1.1 := by
  cases hpending : frame.2.2.1 with
  | nil =>
      rw [physicalTypeEnteredStepProgram_run_final
        d default frame rest hpending cache
          lastRow]
      apply physicalTypeStackFinalizeProgram_stack_bounded
        d n frame rest hstack
      intro parent tail hrest
      subst rest
      exact alignedPhysicalTypeStack_parent_room_of_frame
        default operation support label
        markers rows frame parent tail haligned
  | cons value remaining =>
      rw [physicalTypeEnteredStepProgram_run_pending
        d default frame rest value remaining
          hpending cache lastRow]
      have hprefix : frame.2.1.length < n :=
        enteredPhysicalFrame_prefix_lt
          frame rest hnonterminal hentered
      have hstackDepth :
          (frame :: rest).length ≤ n :=
        depthExactPhysicalTypeStack_room_for_child
          frame rest hdepth hprefix
      exact physicalTypeStackScheduleChildProgram_preserves_bounded
        d n default (frame :: rest)
          hstack hstackDepth
          (by intro current tail heq
              cases heq
              exact hprefix)

end SymPlGH.Problem.CaiChen
