module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchDepth

/-!
# Entered physical frames have nonterminal prefixes

The controller enters a frame only after a nonterminal cache miss.
A newly pushed child remains unentered, and returning from a child
does not alter its parent's prefix. This invariant supplies the
strict prefix bound needed for bounded child pushes.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Every entered frame still has a coordinate to inspect. -/
def AreEnteredPhysicalFramesNonterminal
    {d : ℕ} (n : ℕ)
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  ∀ frame ∈ stack,
    frame.1 = true → frame.2.1.length < n

/-- Entering the top frame preserves nonterminality when its
prefix is strictly shorter than the declared arity. -/
theorem physicalTypeStackEnterProgram_preserves_nonterminal
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hrest : AreEnteredPhysicalFramesNonterminal
      n rest)
    (hprefix : frame.2.1.length < n)
    (scanned : List (Fin d)) :
    AreEnteredPhysicalFramesNonterminal n
      ((physicalTypeStackEnterProgram d).run
        (frame :: rest, scanned)) := by
  rw [physicalTypeStackEnterProgram_run]
  intro current hcurrent hentered
  rcases List.mem_cons.mp hcurrent with htop | hlower
  · subst current
    simpa [physicalTypeStackEnteredFrame] using hprefix
  · exact hrest current hlower hentered

/-- Scheduling a child preserves nonterminality. The fresh child is
unentered even when it reaches the terminal prefix length. -/
theorem physicalTypeStackScheduleChildProgram_preserves_nonterminal
    {d n : ℕ} (default : Fin d)
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : AreEnteredPhysicalFramesNonterminal
      n stack) :
    AreEnteredPhysicalFramesNonterminal n
      ((physicalTypeStackScheduleChildProgram
        d default).run stack).2 := by
  cases stack with
  | nil =>
      simp [physicalTypeStackScheduleChildProgram_run,
        AreEnteredPhysicalFramesNonterminal]
  | cons frame rest =>
      cases hpending : frame.2.2.1 with
      | nil =>
          simpa [physicalTypeStackScheduleChildProgram_run,
            hpending] using hstack
      | cons value remaining =>
          rw [physicalTypeStackScheduleChildProgram_run]
          simp only [hpending]
          intro current hcurrent hentered
          rcases List.mem_cons.mp hcurrent with
            hchild | hparentOrRest
          · subst current
            simp [freshPhysicalTypeChild] at hentered
          · rcases List.mem_cons.mp hparentOrRest with
              hparent | hrest
            · subst current
              exact hstack frame (by simp) hentered
            · exact hstack current (by simp [hrest])
                hentered

/-- Popping a child and appending its result leaves every remaining
entered prefix unchanged. -/
theorem physicalTypeStackPopReturnProgram_preserves_nonterminal
    {d n : ℕ}
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d))
    (hstack : AreEnteredPhysicalFramesNonterminal
      n stack) :
    AreEnteredPhysicalFramesNonterminal n
      ((physicalTypeStackPopReturnProgram
        d).run (stack, row)) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackPopReturnProgram_run,
        physicalTypeStackReturnProgram_run,
        AreEnteredPhysicalFramesNonterminal]
  | cons frame rest =>
      cases rest with
      | nil =>
          simp [physicalTypeStackPopReturnProgram_run,
            physicalTypeStackReturnProgram_run,
            AreEnteredPhysicalFramesNonterminal]
      | cons parent tail =>
          rw [physicalTypeStackPopReturnProgram_run,
            physicalTypeStackReturnProgram_run]
          simp only [List.drop_one,
            List.tail_cons]
          intro current hcurrent hentered
          rcases List.mem_cons.mp hcurrent with
            hparent | htail
          · subst current
            exact hstack parent (by simp)
              (by simpa [physicalTypeStackFrameWithReturned]
                using hentered)
          · exact hstack current (by simp [htail])
              hentered

/-- The top prefix of an entered frame is strictly shorter than
arity, independently of the pending child row. -/
theorem enteredPhysicalFrame_prefix_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hstack : AreEnteredPhysicalFramesNonterminal
      n (frame :: rest))
    (hentered : frame.1 = true) :
    frame.2.1.length < n :=
  hstack frame (by simp) hentered

/-- The complete source-paid controller preserves the nonterminal
condition on every entered frame. The declared marker count and
bounded prefix lengths make the terminal query tag decisive. -/
theorem physicalTypeSearchStepProgram_preserves_nonterminal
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
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hbounded : IsBoundedPhysicalTypeStack
      d (arity context) stack)
    (hstack : AreEnteredPhysicalFramesNonterminal
      (arity context) stack) :
    AreEnteredPhysicalFramesNonterminal
      (arity context)
      (((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((stack, cache), lastRow))).2.1.1) := by
  cases stack with
  | nil =>
      simpa only [physicalTypeSearchStepProgram_run_empty]
        using hstack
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
              exact physicalTypeStackPopReturnProgram_preserves_nonterminal
                (frame :: rest) _ hstack
          | cons value remaining =>
              rw [physicalTypeEnteredStepProgram_run_pending
                d default frame rest value remaining
                  hpending cache lastRow]
              exact physicalTypeStackScheduleChildProgram_preserves_nonterminal
                default (frame :: rest) hstack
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
              exact physicalTypeStackPopReturnProgram_preserves_nonterminal
                (frame :: rest) _ hstack
          | false =>
              cases hterminal : branch.2.2 with
              | true =>
                  rw [physicalTypeUnenteredStepProgram_run_terminal
                    contextEncoding d default operation
                      arity support label oracle context
                        markers rows frame rest cache lastRow
                          hhit hterminal]
                  rw [physicalTypeStackTerminalReturnProgram_run]
                  exact physicalTypeStackPopReturnProgram_preserves_nonterminal
                    (frame :: rest) _ hstack
              | false =>
                  rw [physicalTypeUnenteredStepProgram_run_enter
                    contextEncoding d default operation
                      arity support label oracle context
                        markers rows frame rest cache lastRow
                          hhit hterminal]
                  have hnotEq :
                      frame.2.1.length ≠
                        arity context := by
                    intro heq
                    have htag :=
                      (physicalTypeStackTopQueryProgram_terminal_iff
                        contextEncoding d default operation
                        arity support label oracle context
                        markers hlen rows frame rest cache).mpr
                          heq
                    rw [hterminal] at htag
                    cases htag
                  have hprefix :
                      frame.2.1.length <
                        arity context := by
                    have hle :=
                      (hbounded.2 frame (by simp)).1
                    omega
                  exact physicalTypeStackEnterProgram_preserves_nonterminal
                    frame rest (by
                      intro current hcurrent hcurrentEntered
                      exact hstack current
                        (by simp [hcurrent])
                          hcurrentEntered)
                    hprefix _

end SymPlGH.Problem.CaiChen
