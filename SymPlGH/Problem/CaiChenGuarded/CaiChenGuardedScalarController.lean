module

public import SymPlGH.Problem.CaiChen.CaiChenValidPacketGuard
/-!
# Finite call/return state for the guarded scalar client

The pending frame list is a physical call stack. Descending either
pushes one frame and moves to the unique child or produces an answer.
An answer pops and resumes one frame. A completed root is stationary.
The transition is a semantic specification for a costed one-step
machine.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Pending return frames, current source-bearing call, and an
optional finished answer. `none` means the call is descending. -/
abbrev GuardedScalarControllerState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  List (StackScalarReturnFrame P) ×
    (StackScalarRuntimeContext P L × Option P.K)

/-- The bit encoding of `GuardedScalarControllerState P L`. -/
noncomputable def guardedScalarControllerStateEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (GuardedScalarControllerState P L) :=
  prodBitEncoding
    (listBitEncoding (stackScalarReturnFrameEncoding P))
    (prodBitEncoding
      (stackScalarRuntimeContextEncoding P L)
      (optionBitEncoding P.bitEncoding))

/-- One total call/return transition. The active level is read from
the encoded call; an answer with no pending frame is stationary. -/
noncomputable def guardedScalarControllerStep
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    GuardedScalarControllerState P L →
      GuardedScalarControllerState P L
  | (frames, (call, none)) =>
      if call.2.2.1 = 0 then
        (frames,
          (call, some
            ((terminalStackScalarProgram P L fallback).run
              call)))
      else
        match (stackScalarGuardedPivotCallProgram P L fallback
          operation).run call with
        | none => (frames, (call, some 0))
        | some (child, frame) =>
            (frame :: frames, (child, none))
  | ([], (call, some answer)) =>
      ([], (call, some answer))
  | (frame :: frames, (call, some answer)) =>
      (frames,
        (call, some
          ((stackScalarReturnFrameResumeProgram P).run
            (frame, answer))))

/-- Finite execution of the scalar controller, with the number of
steps supplied outside the semantic state. -/
noncomputable def guardedScalarControllerIterate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ℕ → GuardedScalarControllerState P L →
      GuardedScalarControllerState P L
  | 0, state => state
  | steps + 1, state =>
      guardedScalarControllerStep P L fallback operation
        (guardedScalarControllerIterate P L fallback
          operation steps state)

/-- Iterating the guarded scalar controller is additive in the number of steps. -/
theorem guardedScalarControllerIterate_add
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (first second : ℕ)
    (state : GuardedScalarControllerState P L) :
    guardedScalarControllerIterate P L fallback operation
      (first + second) state =
    guardedScalarControllerIterate P L fallback operation
      second
      (guardedScalarControllerIterate P L fallback operation
        first state) := by
  induction second with
  | zero => rfl
  | succ second ih =>
      rw [Nat.add_succ]
      simp only [guardedScalarControllerIterate, ih]

/-- At a well-formed fresh scalar call, the physical call/return
transition produces its exact marginal in at most two steps per
suffix level. The caller's pending frames remain untouched. -/
theorem guardedScalarController_returns
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (level : ℕ) (pre : List (Fin d)) (colour : Fin d)
    (frames : List (StackScalarReturnFrame P))
    (hlevel : level ≤ stack.length)
    (hcount : (pre.length + 1) + level =
      input.val.variableCount) :
    ∃ steps ≤ 2 * (level + 1),
      ∃ returned : StackScalarRuntimeContext P L,
        guardedScalarControllerIterate P L fallback
          operation steps
            (frames,
              ((input, (stack,
                (level, (pre, colour)))), none)) =
          (frames,
            (returned, some
              (suffixMarginal (rawListWeight L input) level
                (pre ++ [colour])))) := by
  induction level generalizing pre colour frames with
  | zero =>
      refine ⟨1, by omega,
        (input, (stack, (0, (pre, colour)))), ?_⟩
      have hterminal := terminalStackScalarProgram_exact_zero
        P L fallback input stack pre colour (by omega)
      simp [guardedScalarControllerIterate,
        guardedScalarControllerStep, hterminal]
  | succ level ih =>
      have hprevious : level < stack.length := by omega
      have hprefix : (pre ++ [colour]).length =
          originalMarginalPrefixArity P L (input, level) := by
        simp only [originalMarginalPrefixArity,
          List.length_append, List.length_singleton]
        omega
      cases hpacket :
          (stackIndexedNormalizedPacketProgram P L fallback
            operation).run
              (stack, (level, pre ++ [colour])) with
      | none =>
          obtain ⟨hcall, hzero⟩ :=
            validOriginalMarginalPacketStack_guardedZero
              P L fallback operation input stack hstack
              level hprevious pre colour hprefix hpacket
          refine ⟨1, by omega,
            (input, (stack, (level + 1, (pre, colour)))), ?_⟩
          simp [guardedScalarControllerIterate,
            guardedScalarControllerStep, hcall, hzero]
      | some pair =>
          rcases pair with ⟨pivot, printed⟩
          let parent : StackScalarRuntimeContext P L :=
            (input, (stack, (level + 1, (pre, colour))))
          let child : StackScalarRuntimeContext P L :=
            (input, (stack,
              (level, (pre ++ [colour], pivot))))
          let frame : StackScalarReturnFrame P :=
            ((pivot, printed), printed.sum)
          have hchildCount :
              ((pre ++ [colour]).length + 1) + level =
                input.val.variableCount := by
            simp only [List.length_append,
              List.length_singleton]
            omega
          obtain ⟨childSteps, hsteps, returned,
            hchildReturn⟩ :=
              ih (pre ++ [colour]) pivot (frame :: frames)
                (by omega) hchildCount
          have hchildAnswer :
              suffixMarginal (rawListWeight L input) level
                (pre ++ [colour] ++ [pivot]) =
              suffixMarginal (rawListWeight L input) level
                (pre ++ [colour] ++ [pivot]) := rfl
          obtain ⟨hcall, hresume⟩ :=
            validOriginalMarginalPacketStack_guardedPresent
              P L fallback operation input stack hstack
              level hprevious pre colour pivot printed
              hprefix hpacket
              (suffixMarginal (rawListWeight L input) level
                (pre ++ [colour] ++ [pivot])) hchildAnswer
          have hfirst :
              guardedScalarControllerIterate P L fallback
                operation 1 (frames, (parent, none)) =
                  (frame :: frames, (child, none)) := by
            simp [guardedScalarControllerIterate,
              guardedScalarControllerStep, parent, child,
              frame, hcall]
          have hlast :
              guardedScalarControllerIterate P L fallback
                operation 1
                  (frame :: frames,
                    (returned, some
                      (suffixMarginal (rawListWeight L input)
                        level
                        (pre ++ [colour] ++ [pivot])))) =
                (frames,
                  (returned, some
                    (suffixMarginal (rawListWeight L input)
                      (level + 1) (pre ++ [colour])))) := by
            simpa only [guardedScalarControllerIterate,
              guardedScalarControllerStep] using
                congrArg
                  (fun value : P.K =>
                    (frames, (returned, some value)))
                  (by simpa only [frame] using hresume)
          refine ⟨1 + childSteps + 1, by omega,
            returned, ?_⟩
          change guardedScalarControllerIterate P L fallback
              operation (1 + childSteps + 1)
                (frames, (parent, none)) = _
          rw [guardedScalarControllerIterate_add,
            guardedScalarControllerIterate_add, hfirst,
            hchildReturn, hlast]

/-- With no pending caller, a returned scalar is a stationary
controller state. -/
theorem guardedScalarControllerStep_done
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (call : StackScalarRuntimeContext P L)
    (answer : P.K) :
    guardedScalarControllerStep P L fallback operation
      ([], (call, some answer)) =
        ([], (call, some answer)) := rfl

/-- Once an answer is present the controller stays done. -/
theorem guardedScalarControllerIterate_done
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (steps : ℕ) (call : StackScalarRuntimeContext P L)
    (answer : P.K) :
    guardedScalarControllerIterate P L fallback operation
      steps ([], (call, some answer)) =
        ([], (call, some answer)) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [guardedScalarControllerIterate, ih,
        guardedScalarControllerStep_done]

/-- A fixed budget of two steps per level suffices at a root, since
every step after the answer appears is stationary. -/
theorem guardedScalarController_fixedBudget_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (level : ℕ) (pre : List (Fin d)) (colour : Fin d)
    (hlevel : level ≤ stack.length)
    (hcount : (pre.length + 1) + level =
      input.val.variableCount) :
    ∃ returned : StackScalarRuntimeContext P L,
      guardedScalarControllerIterate P L fallback operation
        (2 * (level + 1))
          ([],
            ((input, (stack,
              (level, (pre, colour)))), none)) =
        ([],
          (returned, some
            (suffixMarginal (rawListWeight L input) level
              (pre ++ [colour])))) := by
  obtain ⟨steps, hsteps, returned, hreturn⟩ :=
    guardedScalarController_returns P L fallback operation
      input stack hstack level pre colour [] hlevel hcount
  refine ⟨returned, ?_⟩
  have hdecomp :
      steps + (2 * (level + 1) - steps) =
        2 * (level + 1) := Nat.add_sub_of_le hsteps
  rw [← hdecomp, guardedScalarControllerIterate_add,
    hreturn, guardedScalarControllerIterate_done]

end SymPlGH.Problem.CaiChen
