module

public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedPacketSourceBitCap

/-!
# Selected-packet clause of the guarded scalar step resource

The indexed-selector output is bounded by the original checked CSP
word. The remaining branchwise scalar-size resources concern the
terminal value, zero, and return multiplication.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Answer-word conditions at one guarded scalar state. The indexed
packet condition is supplied separately by the source-paid selector
theorem. -/
def GuardedScalarAnswerStepByteResources
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (input : CheckedRawCSP L)
    (answerBound : ℕ)
    (state : GuardedScalarControllerState P L) : Prop :=
  ∀ (frames : List (StackScalarReturnFrame P))
      (stack : OriginalMarginalPacketStack P L)
      (level : ℕ) (pre : List (Fin d))
      (colour : Fin d) (answer : Option P.K),
    state = (frames,
      ((input, (stack, (level, (pre, colour)))),
        answer)) →
    (level = 0 →
      P.bitEncoding.size
        ((terminalStackScalarProgram P L fallback).run
          (input, (stack, (level, (pre, colour))))) ≤
        answerBound) ∧
    P.bitEncoding.size (0 : P.K) ≤ answerBound ∧
    (∀ (frame : StackScalarReturnFrame P)
      (rest : List (StackScalarReturnFrame P))
      (value : P.K),
      frames = frame :: rest → answer = some value →
      P.bitEncoding.size (value * frame.2) ≤ answerBound)

/-- A source-paid runtime invariant and answer-word resources
provide the complete local byte resources. The indexed packet
condition is proved from the fixed selector's output-size bound. -/
theorem guardedScalarStepByteResources_of_answerResources
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ constant exponent : ℕ,
      ∀ (input : CheckedRawCSP L)
        (answerBound : ℕ)
        (state : GuardedScalarControllerState P L),
      GuardedScalarRuntimeByteInvariant P L fallback
        operation input
          (indexedPacketOriginalSourceBudget P L constant
            exponent ((checkedRawCSPBitEncoding L).size
              input))
          answerBound state →
      GuardedScalarAnswerStepByteResources P L fallback
        input answerBound state →
      GuardedScalarStepByteResources P L fallback operation
        input
          (indexedPacketOriginalSourceBudget P L constant
            exponent ((checkedRawCSPBitEncoding L).size
              input))
          answerBound state := by
  obtain ⟨constant, exponent, hpacketWord⟩ :=
    stackIndexedNormalizedPacket_reachedPresentSourceSize
      P L fallback operation
  refine ⟨constant, exponent, ?_⟩
  intro input answerBound state hstate hanswerResources
    frames stack level pre colour answer hEq
  obtain ⟨hterminal, hzero, hresume⟩ :=
    hanswerResources frames stack level pre colour
      answer hEq
  obtain ⟨sourceFrames, sourceStack, sourceLevel,
    sourcePre, sourceColour, sourceAnswer, hsourceEq,
    _hvalid, hdepth, hrecords, hcount, _hbalance,
    _hframes, _hanswer⟩ := hstate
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
  subst stack
  subst level
  subst pre
  subst colour
  subst answer
  refine ⟨?_, hterminal, hzero, hresume⟩
  intro pivot vector hselected
  exact hpacketWord input sourceStack sourceLevel sourcePre
    sourceColour pivot
    vector hdepth hrecords hcount hselected

end SymPlGH.Problem.CaiChen
