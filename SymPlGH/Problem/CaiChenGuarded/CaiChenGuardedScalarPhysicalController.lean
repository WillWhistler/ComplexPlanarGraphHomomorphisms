module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarStepProgram

/-!
# Uniform physical host for one guarded scalar call

The standard TM2 step machine and a fixed reset are installed in
the capped threaded fold. The public input supplies unit markers and
a unary cap. Exactness at a valid packet stack requires a cap on every
prefix state reached from that checked source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- One fixed machine for a fixed presentation, language, fallback
colour, and Mal'tsev table. It does not capture a variable CSP code. -/
noncomputable def physicalCappedGuardedScalarController
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((ℕ × GuardedScalarControllerState P L) × List Unit)
      (ℕ × GuardedScalarControllerState P L)
      (inputEncoding
        (cappedThreadStateEncoding
          (guardedScalarControllerStateEncoding P L))
        unitBitEncoding)
      (cappedThreadStateEncoding
        (guardedScalarControllerStateEncoding P L)) :=
  cappedGuardedScalarController P L
    (guardedScalarControllerStepProgram P L fallback
      operation)
    (guardedScalarControllerReset P L fallback)

/-- The actual physical host returns the exact original marginal
when the completed packet stack is valid, the marker count is
correct, and every reached state fits the supplied cap. -/
theorem physicalCappedGuardedScalarController_exact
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
      input.val.variableCount)
    (cap : ℕ) (markers : List Unit)
    (hmarkers : markers.length = 2 * (level + 1))
    (hcap : ∀ consumed remaining,
      markers = consumed ++ remaining →
      (guardedScalarControllerStateEncoding P L).size
        (stateAfter
          (guardedScalarControllerStepClient P L
            (guardedScalarControllerStepProgram P L fallback
              operation)).run
          ([],
            ((input, (stack,
              (level, (pre, colour)))), none)) consumed) ≤
        cap) :
    ∃ returned : StackScalarRuntimeContext P L,
      (physicalCappedGuardedScalarController P L fallback
        operation).run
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
  exact cappedGuardedScalarController_exact
    P L fallback operation
    (guardedScalarControllerStepProgram P L fallback
      operation)
    (guardedScalarControllerReset P L fallback)
    input stack hstack level pre colour hlevel hcount
    cap markers hmarkers
    (guardedScalarControllerStepProgram_run
      P L fallback operation) hcap

end SymPlGH.Problem.CaiChen
