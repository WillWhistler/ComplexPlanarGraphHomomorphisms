module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarUnaryCapSourceExact
public import SymPlGH.Problem.CaiChen.CaiChenRecursivePacketStackIndexedTransition

/-!
# Extract the costed guarded scalar answer

The source-word unary cap and the guarded controller are already one
fixed standard TM2 program. This module reads the optional field
answer from its return state, using zero for malformed runs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Read the answer field from a capped scalar-controller state. -/
noncomputable def guardedScalarCappedAnswerProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (ℕ × GuardedScalarControllerState P L) P.K
      (cappedThreadStateEncoding
        (guardedScalarControllerStateEncoding P L))
      P.bitEncoding := by
  let F := listBitEncoding (stackScalarReturnFrameEncoding P)
  let C := stackScalarRuntimeContextEncoding P L
  let O := optionBitEncoding P.bitEncoding
  let Tail := prodBitEncoding C O
  let S := guardedScalarControllerStateEncoding P L
  let payload : Program _ _
      (cappedThreadStateEncoding S) S :=
    projectSecond unaryNatBitEncoding S
  let callAnswer : Program _ _
      (cappedThreadStateEncoding S) Tail :=
    (projectSecond F Tail).comp payload
  let answer : Program _ _
      (cappedThreadStateEncoding S) O :=
    (projectSecond C O).comp callAnswer
  exact (optionGetD P.bitEncoding 0).comp answer

/-- One fixed costed scalar client for a source-bearing packet-stack
call, with a unary state cap computed from the original CSP word. -/
noncomputable def physicalGuardedScalarUnaryCapValueProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (constant exponent : ℕ) :
    Program (StackScalarRuntimeContext P L) P.K
      (stackScalarRuntimeContextEncoding P L)
      P.bitEncoding :=
  (guardedScalarCappedAnswerProgram P L).comp
    (physicalGuardedScalarWithUnaryCap P L fallback
      operation constant exponent)

/-- Exactness requires a valid stack, its original-source record
budget, and a query at or below the stack's current level. -/
theorem exists_physicalGuardedScalarUnaryCapValueProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ constant exponent : ℕ,
      ∀ (input : CheckedRawCSP L)
        (stack : OriginalMarginalPacketStack P L),
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack →
      ∀ (level : ℕ) (pre : List (Fin d))
        (colour : Fin d),
      level ≤ stack.length →
      (pre.length + 1) + level =
        input.val.variableCount →
      (physicalGuardedScalarUnaryCapValueProgram P L
        fallback operation constant exponent).run
          (input, (stack, (level, (pre, colour)))) =
        suffixMarginal (rawListWeight L input) level
          (pre ++ [colour]) := by
  obtain ⟨constant, exponent, hexact⟩ :=
    physicalGuardedScalarWithUnaryCap_exact P L
      fallback operation
  refine ⟨constant, exponent, ?_⟩
  intro input stack hsource level pre colour hlevel hcount
  obtain ⟨returned, hrun⟩ :=
    hexact input stack hsource.1 hsource.2.1
      hsource.2.2 level pre colour hlevel hcount
  simp [physicalGuardedScalarUnaryCapValueProgram,
    guardedScalarCappedAnswerProgram, hrun,
    Program.comp_run, projectSecond_run,
    optionGetD_run]
  rfl

end SymPlGH.Problem.CaiChen
