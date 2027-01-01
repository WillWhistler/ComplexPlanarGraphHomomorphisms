module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarController
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Costed finite host for a guarded scalar controller step

The host physically iterates one supplied costed state transition
over a list of unit markers. Its unary cap checks every intermediate
state. Exactness retains the one-step implementation equation and a
cap for the displayed source as explicit hypotheses.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Ignore each public unit marker and run the one-step controller
machine on the carried state. -/
noncomputable def guardedScalarControllerStepClient
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (step : Program
      (GuardedScalarControllerState P L)
      (GuardedScalarControllerState P L)
      (guardedScalarControllerStateEncoding P L)
      (guardedScalarControllerStateEncoding P L)) :
    Program
      (GuardedScalarControllerState P L × Unit)
      (GuardedScalarControllerState P L)
      (prodBitEncoding
        (guardedScalarControllerStateEncoding P L)
        unitBitEncoding)
      (guardedScalarControllerStateEncoding P L) :=
  step.comp
    (projectFirst
      (guardedScalarControllerStateEncoding P L)
      unitBitEncoding)

/-- The bounded host runs one guarded scalar controller step. -/
@[simp] theorem guardedScalarControllerStepClient_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (step : Program
      (GuardedScalarControllerState P L)
      (GuardedScalarControllerState P L)
      (guardedScalarControllerStateEncoding P L)
      (guardedScalarControllerStateEncoding P L))
    (state : GuardedScalarControllerState P L)
    (marker : Unit) :
    (guardedScalarControllerStepClient P L step).run
      (state, marker) = step.run state := rfl

/-- A standard TM2 program for the finite call/return loop. The
input provides its unit-step budget and a unary state-size cap. -/
noncomputable def cappedGuardedScalarController
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (step : Program
      (GuardedScalarControllerState P L)
      (GuardedScalarControllerState P L)
      (guardedScalarControllerStateEncoding P L)
      (guardedScalarControllerStateEncoding P L))
    (reset : GuardedScalarControllerState P L) :
    Program
      ((ℕ × GuardedScalarControllerState P L) × List Unit)
      (ℕ × GuardedScalarControllerState P L)
      (inputEncoding
        (cappedThreadStateEncoding
          (guardedScalarControllerStateEncoding P L))
        unitBitEncoding)
      (cappedThreadStateEncoding
        (guardedScalarControllerStateEncoding P L)) :=
  cappedThreadFold
    (guardedScalarControllerStateEncoding P L)
    unitBitEncoding
    (guardedScalarControllerStepClient P L step)
    reset

private theorem guardedScalarController_fold_eq_iterate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (step : Program
      (GuardedScalarControllerState P L)
      (GuardedScalarControllerState P L)
      (guardedScalarControllerStateEncoding P L)
      (guardedScalarControllerStateEncoding P L))
    (hstep : ∀ state,
      step.run state =
        guardedScalarControllerStep P L fallback operation
          state)
    (state : GuardedScalarControllerState P L)
    (markers : List Unit) :
    foldWords (guardedScalarControllerStepClient P L step).run
      (state, markers) =
    guardedScalarControllerIterate P L fallback operation
      markers.length state := by
  induction markers generalizing state with
  | nil => rfl
  | cons marker markers ih =>
      change foldWords
          (guardedScalarControllerStepClient P L step).run
          ((guardedScalarControllerStepClient P L step).run
            (state, marker), markers) = _
      rw [ih, guardedScalarControllerStepClient_run,
        hstep]
      simp only [List.length_cons]
      have hadd := guardedScalarControllerIterate_add P L
        fallback operation 1 markers.length state
      simpa only [guardedScalarControllerIterate,
        Nat.add_comm] using hadd.symm

/-- With a cap for each displayed prefix, the costed host has the
same run as the semantic finite controller. -/
theorem cappedGuardedScalarController_run_of_cap
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (step : Program
      (GuardedScalarControllerState P L)
      (GuardedScalarControllerState P L)
      (guardedScalarControllerStateEncoding P L)
      (guardedScalarControllerStateEncoding P L))
    (reset state : GuardedScalarControllerState P L)
    (cap : ℕ) (markers : List Unit)
    (hstep : ∀ state,
      step.run state =
        guardedScalarControllerStep P L fallback operation
          state)
    (hcap : ∀ consumed remaining,
      markers = consumed ++ remaining →
      (guardedScalarControllerStateEncoding P L).size
        (stateAfter
          (guardedScalarControllerStepClient P L step).run
          state consumed) ≤ cap) :
    (cappedGuardedScalarController P L step reset).run
      ((cap, state), markers) =
        (cap,
          guardedScalarControllerIterate P L fallback
            operation markers.length state) := by
  rw [cappedGuardedScalarController,
    cappedThreadFold_run_of_prefixBound
      (guardedScalarControllerStateEncoding P L)
      unitBitEncoding
      (guardedScalarControllerStepClient P L step)
      reset state cap markers hcap]
  rw [guardedScalarController_fold_eq_iterate
    P L fallback operation step hstep state markers]

/-- A complete valid packet stack and an original-source cap turn
the physically bounded host into an exact scalar call at one root.
The one-step controller machine and unit-marker list are resources. -/
theorem cappedGuardedScalarController_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (step : Program
      (GuardedScalarControllerState P L)
      (GuardedScalarControllerState P L)
      (guardedScalarControllerStateEncoding P L)
      (guardedScalarControllerStateEncoding P L))
    (reset : GuardedScalarControllerState P L)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (level : ℕ) (pre : List (Fin d)) (colour : Fin d)
    (hlevel : level ≤ stack.length)
    (hcount : (pre.length + 1) + level =
      input.val.variableCount)
    (cap : ℕ) (markers : List Unit)
    (hmarkers : markers.length = 2 * (level + 1))
    (hstep : ∀ state,
      step.run state =
        guardedScalarControllerStep P L fallback operation
          state)
    (hcap : ∀ consumed remaining,
      markers = consumed ++ remaining →
      (guardedScalarControllerStateEncoding P L).size
        (stateAfter
          (guardedScalarControllerStepClient P L step).run
          ([],
            ((input, (stack,
              (level, (pre, colour)))), none)) consumed) ≤
        cap) :
    ∃ returned : StackScalarRuntimeContext P L,
      (cappedGuardedScalarController P L step reset).run
        ((cap,
          ([],
            ((input, (stack,
              (level, (pre, colour)))), none))),
          markers) =
      (cap,
        ([],
          (returned, some
            (suffixMarginal (rawListWeight L input) level
              (pre ++ [colour]))))) := by
  obtain ⟨returned, hresult⟩ :=
    guardedScalarController_fixedBudget_exact P L fallback
      operation input stack hstack level pre colour hlevel
      hcount
  refine ⟨returned, ?_⟩
  rw [cappedGuardedScalarController_run_of_cap P L fallback
    operation step reset _ cap markers hstep hcap,
    hmarkers, hresult]

end SymPlGH.Problem.CaiChen
