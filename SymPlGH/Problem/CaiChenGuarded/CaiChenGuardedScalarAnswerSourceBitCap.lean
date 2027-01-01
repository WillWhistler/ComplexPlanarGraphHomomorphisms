module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarSelectedPacketSourceBitCap
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarRuntimeByteInvariant
public import SymPlGH.Problem.CaiChen.CaiChenOriginalRayTableSourceBitCap

/-!
# Source-relative field-word cap for guarded scalar answers

An exact original marginal has a fixed affine bit bound in the
checked CSP word. This directly pays for the terminal branch and for
any resumed product certified equal to an original marginal.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- One source-relative allowance for an exact original marginal
or the literal zero answer. -/
noncomputable def guardedScalarAnswerSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (sourceBits : ℕ) : ℕ :=
  max (originalMarginalFieldSourceBitBudget P L sourceBits)
    (P.bitEncoding.size (0 : P.K))

/-- The marginals are bounded by the answer source budget. -/
theorem originalMarginal_size_le_answerSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (level : ℕ) (pre : List (Fin d))
    (hcount : pre.length + level =
      input.val.variableCount) :
    P.bitEncoding.size
      (suffixMarginal (rawListWeight L input) level pre) ≤
        guardedScalarAnswerSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input) := by
  have hfield := rawListWeight_suffixMarginal_fieldSize_le_source
    P L input level pre hcount
  exact hfield.trans (Nat.le_max_left _ _)

/-- Zero is bounded by the answer source budget. -/
theorem zero_size_le_answerSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L) :
    P.bitEncoding.size (0 : P.K) ≤
      guardedScalarAnswerSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  exact Nat.le_max_right _ _

/-- At a complete assignment query, the physical terminal scalar
fits the same original-CSP answer budget. -/
theorem terminalStackScalarProgram_answerSourceSize
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (pre : List (Fin d)) (colour : Fin d)
    (hcount : pre.length + 1 =
      input.val.variableCount) :
    P.bitEncoding.size
      ((terminalStackScalarProgram P L fallback).run
        (input, (stack, (0, (pre, colour))))) ≤
      guardedScalarAnswerSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  rw [terminalStackScalarProgram_exact_zero P L fallback
    input stack pre colour hcount]
  apply originalMarginal_size_le_answerSourceBudget
    P L input 0 (pre ++ [colour])
  simpa only [List.length_append, List.length_singleton,
    add_zero] using hcount

/-- An exact return identity turns a field product into a direct
original-marginal bit bound, independently of the number of pending
frames. -/
theorem returnProduct_size_le_answerSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (value : P.K) (frame : StackScalarReturnFrame P)
    (level : ℕ) (pre : List (Fin d))
    (hcount : pre.length + level =
      input.val.variableCount)
    (hexact : value * frame.2 =
      suffixMarginal (rawListWeight L input) level pre) :
    P.bitEncoding.size (value * frame.2) ≤
      guardedScalarAnswerSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  rw [hexact]
  exact originalMarginal_size_le_answerSourceBudget
    P L input level pre hcount

/-- Semantic return resources for a reached controller state. The
call count certifies the terminal query; a present answer resumed
through a pending frame is identified with an arity-correct original
marginal. -/
def GuardedScalarExactReturnResources
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (state : GuardedScalarControllerState P L) : Prop :=
  ∀ (frames : List (StackScalarReturnFrame P))
      (stack : OriginalMarginalPacketStack P L)
      (level : ℕ) (pre : List (Fin d))
      (colour : Fin d) (answer : Option P.K),
    state = (frames,
      ((input, (stack, (level, (pre, colour)))),
        answer)) →
    (pre.length + 1) + level =
      input.val.variableCount ∧
    (∀ (frame : StackScalarReturnFrame P)
      (rest : List (StackScalarReturnFrame P))
      (value : P.K),
      frames = frame :: rest → answer = some value →
      ∃ (returnedLevel : ℕ)
        (returnedPre : List (Fin d)),
        returnedPre.length + returnedLevel =
          input.val.variableCount ∧
        value * frame.2 =
          suffixMarginal (rawListWeight L input)
            returnedLevel returnedPre)

/-- Exact return identities replace all three answer-word size
conditions in the guarded step-resource predicate by one affine
original-CSP bound. -/
theorem guardedScalarAnswerStepByteResources_of_exactReturns
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (input : CheckedRawCSP L)
    (state : GuardedScalarControllerState P L)
    (hsemantic : GuardedScalarExactReturnResources P L
      input state) :
    GuardedScalarAnswerStepByteResources P L fallback
      input
        (guardedScalarAnswerSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input))
      state := by
  intro frames stack level pre colour answer hstate
  obtain ⟨hcount, hreturn⟩ :=
    hsemantic frames stack level pre colour answer hstate
  refine ⟨?_, zero_size_le_answerSourceBudget P L input,
    ?_⟩
  · intro hzero
    subst level
    exact terminalStackScalarProgram_answerSourceSize
      P L fallback input stack pre colour (by omega)
  · intro frame rest value hframes hanswer
    obtain ⟨returnedLevel, returnedPre, hreturnedCount,
      hexact⟩ := hreturn frame rest value hframes hanswer
    exact returnProduct_size_le_answerSourceBudget P L
      input value frame returnedLevel returnedPre
        hreturnedCount hexact

end SymPlGH.Problem.CaiChen
