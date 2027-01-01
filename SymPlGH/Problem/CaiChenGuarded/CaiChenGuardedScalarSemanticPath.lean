module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarPendingPathReturn

/-!
# Logical query carried by a physical scalar controller state

The physical call remains at the deepest child after a return.
The proof-only logical query tracks the marginal represented by a
present answer and the parent packet for the next pending frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Exact semantic provenance for a controller state, rooted at one
source-bearing scalar query. No ghost data is encoded in the TM2
state. -/
def GuardedScalarSemanticPath
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (root : GuardedScalarQuery d)
    (state : GuardedScalarControllerState P L) : Prop :=
  ∃ (frames : List (StackScalarReturnFrame P))
      (level : ℕ) (pre : List (Fin d))
      (colour : Fin d) (answer : Option P.K)
      (current : GuardedScalarQuery d),
    state = (frames,
      ((input, (stack, (level, (pre, colour)))),
        answer)) ∧
    (pre.length + 1) + level =
      input.val.variableCount ∧
    GuardedScalarPendingPath P L fallback operation stack
      root frames current ∧
    (answer = none → current =
      (level, (pre, colour))) ∧
    (∀ value : P.K, answer = some value →
      value = suffixMarginal (rawListWeight L input)
        current.1 (current.2.1 ++ [current.2.2]))

/-- The physical start state has the root as its logical query. -/
theorem guardedScalarSemanticPath_initial
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d)
    (hcount : (pre.length + 1) + level =
      input.val.variableCount) :
    GuardedScalarSemanticPath P L fallback operation
      input stack (level, (pre, colour))
        ([], ((input, (stack,
          (level, (pre, colour)))), none)) := by
  exact ⟨[], level, pre, colour, none,
    (level, (pre, colour)), rfl, hcount,
    .nil _, (fun _ => rfl), (by
      intro value hanswer
      cases hanswer)⟩

/-- Semantic parent-path provenance gives the head-frame return
witness used by the source-paid answer-height host. -/
theorem guardedScalarSemanticPath_exactReturnResources
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hvalid : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (root : GuardedScalarQuery d)
    (hrootCount : (root.2.1.length + 1) + root.1 =
      input.val.variableCount)
    (hrootLevel : root.1 ≤ stack.length)
    (state : GuardedScalarControllerState P L)
    (hsemantic : GuardedScalarSemanticPath P L fallback
      operation input stack root state) :
    GuardedScalarExactReturnResources P L input state := by
  obtain ⟨sourceFrames, sourceLevel, sourcePre,
    sourceColour, sourceAnswer, current, hsourceEq,
    hcount, hpath, _hdescending, hanswer⟩ := hsemantic
  intro frames otherStack level pre colour answer hEq
  rw [hsourceEq] at hEq
  obtain ⟨hFramesEq, hTailEq⟩ := Prod.mk.inj hEq
  obtain ⟨hCallEq, hAnswerEq⟩ := Prod.mk.inj hTailEq
  obtain ⟨_, hStackTailEq⟩ := Prod.mk.inj hCallEq
  obtain ⟨hStackEq, hLevelTailEq⟩ :=
    Prod.mk.inj hStackTailEq
  obtain ⟨hLevelEq, hPreColourEq⟩ :=
    Prod.mk.inj hLevelTailEq
  obtain ⟨hPreEq, hColourEq⟩ :=
    Prod.mk.inj hPreColourEq
  subst frames
  subst otherStack
  subst level
  subst pre
  subst colour
  subst answer
  refine ⟨hcount, ?_⟩
  intro frame rest value hframes hvalue
  subst sourceFrames
  have hvalueExact := hanswer value hvalue
  exact guardedScalarPendingPath_headReturn P L
    fallback operation input stack hvalid root current frame
      rest hrootCount hrootLevel hpath value hvalueExact

/-- Each physical call/return branch preserves the logical current
query and its exact answer equation. A present packet pushes its
actual selected-parent edge; a returned answer pops that edge. -/
theorem guardedScalarControllerStep_semanticPath
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hvalid : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (root : GuardedScalarQuery d)
    (hrootCount : (root.2.1.length + 1) + root.1 =
      input.val.variableCount)
    (hrootLevel : root.1 ≤ stack.length)
    (state : GuardedScalarControllerState P L)
    (hsemantic : GuardedScalarSemanticPath P L fallback
      operation input stack root state) :
    GuardedScalarSemanticPath P L fallback operation
      input stack root
        (guardedScalarControllerStep P L fallback
          operation state) := by
  obtain ⟨frames, level, pre, colour, answer, current,
    rfl, hcount, hpath, hdescending, hanswer⟩ :=
      hsemantic
  cases answer with
  | none =>
      have hcurrent := hdescending rfl
      subst current
      cases level with
      | zero =>
          have hterminal :=
            terminalStackScalarProgram_exact_zero P L
              fallback input stack pre colour (by omega)
          refine ⟨frames, 0, pre, colour,
            some ((terminalStackScalarProgram P L
              fallback).run
                (input, (stack, (0, (pre, colour))))),
            (0, (pre, colour)), ?_, hcount, hpath,
            ?_, ?_⟩
          · simp [guardedScalarControllerStep]
          · intro hnone
            cases hnone
          · intro result hresult
            cases hresult
            exact hterminal
      | succ previous =>
          have hcurrentLevel :=
            guardedScalarPendingPath_level_le_root P L
              fallback operation stack root
                (previous + 1, (pre, colour)) frames
                  hpath
          have hindex : previous < stack.length := by
            omega
          have hprefix : (pre ++ [colour]).length =
              originalMarginalPrefixArity P L
                (input, previous) := by
            simp only [originalMarginalPrefixArity,
              List.length_append, List.length_singleton]
            omega
          cases hpacket :
              (stackIndexedNormalizedPacketProgram P L
                fallback operation).run
                  (stack, (previous,
                    pre ++ [colour])) with
          | none =>
              obtain ⟨hcall, hzero⟩ :=
                validOriginalMarginalPacketStack_guardedZero
                  P L fallback operation input stack
                    hvalid previous hindex pre colour
                    hprefix hpacket
              refine ⟨frames, previous + 1, pre, colour,
                some 0, (previous + 1, (pre, colour)),
                ?_, hcount, hpath, ?_, ?_⟩
              · simp [guardedScalarControllerStep, hcall]
              · intro hnone
                cases hnone
              · intro result hresult
                cases hresult
                exact hzero.symm
          | some pair =>
              rcases pair with ⟨pivot, vector⟩
              have hcall :=
                stackScalarGuardedPivotCallProgram_succ_some
                  P L fallback operation input stack
                    previous pre colour pivot vector
                      hpacket
              refine ⟨((pivot, vector), vector.sum) ::
                frames, previous, pre ++ [colour], pivot,
                none, (previous,
                  (pre ++ [colour], pivot)),
                ?_, ?_, ?_, ?_, ?_⟩
              · simp [guardedScalarControllerStep, hcall]
              · simp only [List.length_append,
                  List.length_singleton] at *
                omega
              · exact .cons previous pre colour pivot
                  vector hpath hpacket
              · intro _
                rfl
              · intro result hresult
                cases hresult
  | some value =>
      cases frames with
      | nil =>
          exact ⟨[], level, pre, colour, some value,
            current, rfl, hcount, hpath, hdescending,
            hanswer⟩
      | cons frame rest =>
          cases hpath with
          | cons previous parentPre parentColour pivot vector
              prior selected =>
              have hparentCount :=
                guardedScalarPendingPath_count P L
                  fallback operation stack root
                    (previous + 1,
                      (parentPre, parentColour)) rest
                    input.val.variableCount hrootCount prior
              have hparentCount' :
                  (parentPre.length + 1) +
                    (previous + 1) =
                      input.val.variableCount := by
                simpa using hparentCount
              have hparentLevel :=
                guardedScalarPendingPath_level_le_root
                  P L fallback operation stack root
                    (previous + 1,
                      (parentPre, parentColour)) rest prior
              have hindex : previous < stack.length := by
                omega
              have hprefix :
                  (parentPre ++ [parentColour]).length =
                    originalMarginalPrefixArity P L
                      (input, previous) := by
                simp only [originalMarginalPrefixArity,
                  List.length_append, List.length_singleton]
                omega
              have hchildAnswer := hanswer value rfl
              have hreturn :=
                (validOriginalMarginalPacketStack_guardedPresent
                  P L fallback operation input stack
                    hvalid previous hindex parentPre
                    parentColour pivot vector hprefix
                    selected value hchildAnswer).2
              have hparentAnswer : value * vector.sum =
                  suffixMarginal (rawListWeight L input)
                    (previous + 1)
                    (parentPre ++ [parentColour]) := by
                simpa only
                  [stackScalarReturnFrameResumeProgram_run]
                    using hreturn
              refine ⟨rest, level, pre, colour,
                some (value * vector.sum),
                (previous + 1,
                  (parentPre, parentColour)),
                ?_, hcount, prior, ?_, ?_⟩
              · simp [guardedScalarControllerStep,
                  stackScalarReturnFrameResumeProgram_run]
              · intro hnone
                cases hnone
              · intro result hresult
                cases hresult
                exact hparentAnswer

/-- The actual costed one-step controller preserves semantic
parent-query provenance at every finite marker prefix. -/
theorem guardedScalarSemanticPath_reached
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hvalid : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d)
    (hlevel : level ≤ stack.length)
    (hcount : (pre.length + 1) + level =
      input.val.variableCount)
    (consumed : List Unit) :
    GuardedScalarSemanticPath P L fallback operation
      input stack (level, (pre, colour))
        (stateAfter
          (guardedScalarControllerStepClient P L
            (guardedScalarControllerStepProgram P L
              fallback operation)).run
          ([], ((input, (stack,
            (level, (pre, colour)))), none)) consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa using guardedScalarSemanticPath_initial P L
        fallback operation input stack level pre colour
          hcount
  | append_singleton before marker ih =>
      rw [stateAfter_append_singleton,
        guardedScalarControllerStepClient_run,
        guardedScalarControllerStepProgram_run]
      exact guardedScalarControllerStep_semanticPath P L
        fallback operation input stack hvalid
          (level, (pre, colour)) hcount hlevel _ ih

end SymPlGH.Problem.CaiChen
