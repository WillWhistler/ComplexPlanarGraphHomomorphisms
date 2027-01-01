module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarPendingPath

/-!
# Exact return from a pending parent path

The head frame's stored vector came from the predecessor packet of
the logical current query. The valid completed stack turns an exact
child answer into the corresponding original parent marginal.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A pending path and an exact child answer identify the head-frame
product with one arity-correct original marginal. -/
theorem guardedScalarPendingPath_headReturn
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hvalid : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (root current : GuardedScalarQuery d)
    (frame : StackScalarReturnFrame P)
    (frames : List (StackScalarReturnFrame P))
    (hrootCount : (root.2.1.length + 1) + root.1 =
      input.val.variableCount)
    (hrootLevel : root.1 ≤ stack.length)
    (hpath : GuardedScalarPendingPath P L fallback
      operation stack root (frame :: frames) current)
    (answer : P.K)
    (hanswer : answer =
      suffixMarginal (rawListWeight L input) current.1
        (current.2.1 ++ [current.2.2])) :
    ∃ (returnedLevel : ℕ)
      (returnedPre : List (Fin d)),
      returnedPre.length + returnedLevel =
        input.val.variableCount ∧
      answer * frame.2 =
        suffixMarginal (rawListWeight L input)
          returnedLevel returnedPre := by
  cases hpath with
  | cons previous pre colour pivot vector prior selected =>
      have hparentCount := guardedScalarPendingPath_count
        P L fallback operation stack root
          (previous + 1, (pre, colour)) frames
            input.val.variableCount hrootCount prior
      have hparentCount' : (pre.length + 1) +
          (previous + 1) = input.val.variableCount := by
        simpa using hparentCount
      have hparentLevel :=
        guardedScalarPendingPath_level_le_root P L
          fallback operation stack root
            (previous + 1, (pre, colour)) frames prior
      have hindex : previous < stack.length := by omega
      have hlength : (pre ++ [colour]).length =
          originalMarginalPrefixArity P L
            (input, previous) := by
        simp only [originalMarginalPrefixArity,
          List.length_append, List.length_singleton]
        omega
      have hreturn :=
        (validOriginalMarginalPacketStack_guardedPresent
          P L fallback operation input stack hvalid
            previous hindex pre colour pivot vector
            hlength selected answer hanswer).2
      have hexact : answer * vector.sum =
          suffixMarginal (rawListWeight L input)
            (previous + 1) (pre ++ [colour]) := by
        simpa only [stackScalarReturnFrameResumeProgram_run]
          using hreturn
      refine ⟨previous + 1, pre ++ [colour], ?_, ?_⟩
      · simpa only [List.length_append,
          List.length_singleton] using hparentCount
      · exact hexact

end SymPlGH.Problem.CaiChen
