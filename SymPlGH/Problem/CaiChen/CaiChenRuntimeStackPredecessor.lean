module

public import SymPlGH.Problem.CaiChen.CaiChenTerminalStackProjection

/-!
# Source-preserving predecessor of a recursive stack call

The checked CSP stays in its own encoded field when a positive-level
scalar query moves to the preceding packet index. This transition
only prints a context; the scalar call/return machine is separate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Apply the costed predecessor-context printer while retaining the
literal checked CSP source word. -/
noncomputable def runtimeStackScalarPredecessorProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (StackScalarRuntimeContext P L)
      (CheckedRawCSP L × StackIndexedPacketRowContext P L)
      (stackScalarRuntimeContextEncoding P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (stackIndexedPacketRowContextEncoding P L)) :=
  (stackIndexedScalarPredecessorProgram P L).mapSecond
    (checkedRawCSPBitEncoding L)

/-- The runtime predecessor program lowers the level by one and appends `colour` to `pre`. -/
@[simp] theorem runtimeStackScalarPredecessorProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (runtimeStackScalarPredecessorProgram P L).run
      (input, (stack, (level, (pre, colour)))) =
        (input, (stack, (level - 1,
          pre ++ [colour]))) := by
  rfl

end SymPlGH.Problem.CaiChen
