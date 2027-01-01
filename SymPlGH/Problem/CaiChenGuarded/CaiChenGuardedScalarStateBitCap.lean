module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarCallBitCap
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarController

/-!
# Source-relative byte cap for a guarded scalar controller state

The complete state word is paid by the pending return frames, the
source-bearing call, and its optional answer. Pending-frame count,
packet provenance, and answer size remain runtime invariants.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- One explicit allowance for the full guarded controller state. -/
def guardedScalarStateBitBudget
    (d sourceBits stackBound frameBound answerBound : ℕ) : ℕ :=
  2 * (2 * (sourceBits * (frameBound + 1) + 1)) +
    2 * guardedScalarCallBitBudget d sourceBits
      stackBound + answerBound + 3

/-- Bound a controller state from the byte sizes of its call,
pending frames and optional answer. -/
theorem guardedScalarControllerState_size_le
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d)
    (frames : List (StackScalarReturnFrame P))
    (answer : Option P.K)
    (sourceBits stackBound frameBound answerBound : ℕ)
    (hsourceBits :
      (checkedRawCSPBitEncoding L).size input ≤ sourceBits)
    (hstack : (originalMarginalPacketStackEncoding P L).size
      stack ≤ stackBound)
    (hlevel : level ≤
      (checkedRawCSPBitEncoding L).size input)
    (hpre : pre.length ≤
      (checkedRawCSPBitEncoding L).size input)
    (hframeCount : frames.length ≤ sourceBits)
    (hframes : ∀ frame ∈ frames,
      (stackScalarReturnFrameEncoding P).size frame ≤
        frameBound)
    (hanswer : ∀ value : P.K,
      answer = some value →
        P.bitEncoding.size value ≤ answerBound) :
    (guardedScalarControllerStateEncoding P L).size
      (frames,
        ((input, (stack, (level, (pre, colour)))),
          answer)) ≤
      guardedScalarStateBitBudget d sourceBits stackBound
        frameBound answerBound := by
  have hframeList := listBitEncoding_size_le
    (stackScalarReturnFrameEncoding P) frames
      frameBound hframes
  have hframeBits :
      (listBitEncoding
        (stackScalarReturnFrameEncoding P)).size frames ≤
          2 * (sourceBits * (frameBound + 1) + 1) :=
    hframeList.trans (by gcongr)
  have hcall := guardedScalarCall_size_le P L input
    stack level pre colour stackBound hstack hlevel hpre
  have hcallBits :
      (stackScalarRuntimeContextEncoding P L).size
        (input, (stack, (level, (pre, colour)))) ≤
      guardedScalarCallBitBudget d sourceBits stackBound :=
    hcall.trans (by
      unfold guardedScalarCallBitBudget
      gcongr)
  have hanswerBits :
      (optionBitEncoding P.bitEncoding).size answer ≤
        answerBound + 1 := by
    cases answer with
    | none => simp
    | some value =>
        simpa only [optionBitEncoding_size_some] using
          Nat.add_le_add_right (hanswer value rfl) 1
  simp only [guardedScalarControllerStateEncoding,
    prodBitEncoding_size]
  unfold guardedScalarStateBitBudget
  omega

/-- A source-paid packet stack and source-paid pending packets reduce
the guarded-host state cap to physical depth, prefix, packet and
answer invariants. The return-frame sum is paid by the fixed
presentation's arithmetic output bound. -/
theorem guardedScalarControllerState_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d)
    (frames : List (StackScalarReturnFrame P))
    (answer : Option P.K)
    (packetBound sumConstant sumExponent answerBound : ℕ)
    (hdepth : stack.length ≤ input.val.variableCount)
    (hrecord : ∀ record ∈ stack,
      (originalMarginalPacketRecordEncoding P L).size
        record ≤ completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input))
    (hlevel : level ≤ input.val.variableCount)
    (hpre : pre.length ≤ input.val.variableCount)
    (hframeCount : frames.length ≤ input.val.variableCount)
    (hframePacket : ∀ frame ∈ frames,
      ∃ (pivot : Fin d) (vector : List P.K),
        frame = ((pivot, vector), vector.sum) ∧
        (optionBitEncoding
          (prodBitEncoding (finBitEncoding d)
            (listBitEncoding P.bitEncoding))).size
              (some (pivot, vector)) ≤ packetBound)
    (hsumOutput : ∀ values : List P.K,
      P.bitEncoding.size values.sum ≤
        sumConstant *
          ((listBitEncoding P.bitEncoding).size values + 1) ^
            sumExponent)
    (hanswer : ∀ value : P.K,
      answer = some value →
        P.bitEncoding.size value ≤ answerBound) :
    let S := (checkedRawCSPBitEncoding L).size input
    let stackBound := 2 * (S *
      (completedPacketRecordSourceBudget P L S + 1) + 1)
    let frameBound := 2 * packetBound +
      sumConstant * (packetBound + 1) ^ sumExponent
    (guardedScalarControllerStateEncoding P L).size
      (frames,
        ((input, (stack, (level, (pre, colour)))),
          answer)) ≤
      guardedScalarStateBitBudget d S stackBound
        frameBound answerBound := by
  let S := (checkedRawCSPBitEncoding L).size input
  let stackBound := 2 * (S *
    (completedPacketRecordSourceBudget P L S + 1) + 1)
  let frameBound := 2 * packetBound +
    sumConstant * (packetBound + 1) ^ sumExponent
  have hstack := originalMarginalPacketStack_size_le_source
    P L input stack hdepth hrecord
  have hvars : input.val.variableCount ≤ S := by
    have hraw :=
      input.val.variableCount_le_complexityBitEncoding_size
    change input.val.variableCount ≤ S
    exact hraw
  have hframes : ∀ frame ∈ frames,
      (stackScalarReturnFrameEncoding P).size frame ≤
        frameBound := by
    intro frame hmem
    obtain ⟨pivot, vector, rfl, hpacket⟩ :=
      hframePacket frame hmem
    exact stackScalarReturnFrame_size_le_packetSize
      P pivot vector sumConstant sumExponent packetBound
        hsumOutput hpacket
  exact guardedScalarControllerState_size_le P L input
    stack level pre colour frames answer S stackBound
      frameBound answerBound (le_refl S) hstack
      (hlevel.trans hvars) (hpre.trans hvars)
      (hframeCount.trans hvars) hframes hanswer

end SymPlGH.Problem.CaiChen
