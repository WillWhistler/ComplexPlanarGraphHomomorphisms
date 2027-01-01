module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarSourceProgram
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarAnswerSourceBitCap
/-!
# Source-built physical guarded scalar controller

The source printer constructs the initial state and bounded unit
markers. Composing it with the physical capped controller gives one
fixed standard TM2 program for a complete guarded scalar call.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The same state-word cap pays for twice the active suffix depth
plus two markers whenever that depth fits the original source word. -/
theorem guardedScalarStateBitBudget_markers_le
    (d sourceBits stackBound frameBound answerBound level : ℕ)
    (hlevel : level ≤ sourceBits) :
    2 * (level + 1) ≤
      guardedScalarStateBitBudget d sourceBits stackBound
        frameBound answerBound := by
  have hsize : sourceBits ≤
      sourceBits * (frameBound + 1) := by
    have hunit : 1 ≤ frameBound + 1 := by omega
    have hmul := Nat.mul_le_mul_left sourceBits hunit
    simpa only [mul_one] using hmul
  unfold guardedScalarStateBitBudget
  omega

/-- A single fixed program prints the capped source and then runs
the physical call/return host. Its input is one source-bearing
scalar call and a unary cap. -/
noncomputable def physicalGuardedScalarFromSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (ℕ × StackScalarRuntimeContext P L)
      (ℕ × GuardedScalarControllerState P L)
      (prodBitEncoding unaryNatBitEncoding
        (stackScalarRuntimeContextEncoding P L))
      (cappedThreadStateEncoding
        (guardedScalarControllerStateEncoding P L)) :=
  (physicalCappedGuardedScalarController P L fallback
    operation).comp (guardedScalarControllerSourceProgram
      P L)

/-- The guarded scalar program runs the capped controller from the start state of the call with
    `min (2 * (level + 1)) cap` markers. -/
@[simp] theorem physicalGuardedScalarFromSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level cap : ℕ)
    (pre : List (Fin d)) (colour : Fin d) :
    (physicalGuardedScalarFromSourceProgram P L fallback
      operation).run
        (cap, (input, (stack, (level, (pre, colour))))) =
      (physicalCappedGuardedScalarController P L fallback
        operation).run
          ((cap,
            ([], ((input, (stack,
              (level, (pre, colour)))), none))),
            List.replicate
              (min (2 * (level + 1)) cap) ()) := by
  simp only [physicalGuardedScalarFromSourceProgram,
    Program.comp_run, guardedScalarControllerSourceProgram_run]

end SymPlGH.Problem.CaiChen
