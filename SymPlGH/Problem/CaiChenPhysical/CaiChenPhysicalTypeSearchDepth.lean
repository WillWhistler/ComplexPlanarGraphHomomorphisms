module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchStep
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCapacity

/-!
# Exact depth across the physical type-search controller

The costed controller selects among enter, child push, and return.
An aligned stack starts at depth one, adds a single prefix value on
push, and restores the parent depth on return. The proof below is
independent of cache correctness or row-class semantics.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Every controller step preserves exact physical stack depth,
provided the current stack is aligned with its source scanner. -/
theorem physicalTypeSearchStepProgram_preserves_depthExact
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (haligned : IsAlignedPhysicalTypeStack
      (support context) (label context)
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre)) stack)
    (hdepth : IsDepthExactPhysicalTypeStack stack) :
    IsDepthExactPhysicalTypeStack
      (((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((stack, cache), lastRow))).2.1.1) := by
  cases stack with
  | nil =>
      simpa only [physicalTypeSearchStepProgram_run_empty]
        using hdepth
  | cons frame rest =>
      cases hentered : frame.1 with
      | true =>
          rw [physicalTypeSearchStepProgram_run_entered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          cases hpending : frame.2.2.1 with
          | nil =>
              rw [physicalTypeEnteredStepProgram_run_final
                d default frame rest hpending cache
                  lastRow]
              exact physicalTypeStackFinalizeProgram_preserves_depthExact
                (support context) (label context)
                _ frame rest haligned hdepth cache
          | cons value remaining =>
              rw [physicalTypeEnteredStepProgram_run_pending
                d default frame rest value remaining
                  hpending cache lastRow]
              exact physicalTypeStackScheduleChildProgram_preserves_depthExact
                default (frame :: rest) hdepth
      | false =>
          rw [physicalTypeSearchStepProgram_run_unentered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          let branch :=
            (physicalTypeStackTopQueryProgram
              contextEncoding d default operation
              arity support label oracle).run
                ((context, ((markers, rows),
                    frame :: rest)), cache)
          cases hhit : branch.2.1 with
          | true =>
              rw [physicalTypeUnenteredStepProgram_run_hit
                contextEncoding d default operation
                  arity support label oracle context
                    markers rows frame rest cache lastRow
                      hhit]
              rw [physicalTypeStackHitReturnProgram_run]
              exact physicalTypeStackPopReturnProgram_preserves_depthExact
                (support context) (label context)
                  _ frame rest haligned hdepth _
          | false =>
              cases hterminal : branch.2.2 with
              | true =>
                  rw [physicalTypeUnenteredStepProgram_run_terminal
                    contextEncoding d default operation
                      arity support label oracle context
                        markers rows frame rest cache lastRow
                          hhit hterminal]
                  rw [physicalTypeStackTerminalReturnProgram_run]
                  exact physicalTypeStackPopReturnProgram_preserves_depthExact
                    (support context) (label context)
                      _ frame rest haligned hdepth _
              | false =>
                  rw [physicalTypeUnenteredStepProgram_run_enter
                    contextEncoding d default operation
                      arity support label oracle context
                        markers rows frame rest cache lastRow
                          hhit hterminal]
                  simpa only
                    [physicalTypeStackEnterFromFrameProgram_run,
                      physicalTypeStackEnterProgram_run]
                    using
                      physicalTypeStackEnterProgram_preserves_depthExact
                        (frame :: rest) _ hdepth

end SymPlGH.Problem.CaiChen
