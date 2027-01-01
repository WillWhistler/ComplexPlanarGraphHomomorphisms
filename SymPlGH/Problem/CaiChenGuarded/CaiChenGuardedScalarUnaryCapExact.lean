module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarUnaryCapProgram

/-!
# Exact scalar host at a source-paid unary majorant

The byte invariant is independent of the supplied cap. Consequently
any cap above the explicit source budget can run the same physical
controller without changing the returned scalar.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The guarded scalar from the source is exact within the upper cap. -/
theorem physicalGuardedScalarFromSource_exact_upperCap
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ packetConstant packetExponent sumConstant
        sumExponent : ℕ,
      ∀ (input : CheckedRawCSP L)
        (stack : OriginalMarginalPacketStack P L),
      IsValidOriginalMarginalPacketStack P L fallback
        operation input stack →
      stack.length ≤ input.val.variableCount →
      (∀ record ∈ stack,
        (originalMarginalPacketRecordEncoding P L).size
          record ≤ completedPacketRecordSourceBudget P L
            ((checkedRawCSPBitEncoding L).size input)) →
      ∀ (level : ℕ) (pre : List (Fin d))
        (colour : Fin d),
      level ≤ stack.length →
      (pre.length + 1) + level =
        input.val.variableCount →
      ∀ cap : ℕ,
      let S := (checkedRawCSPBitEncoding L).size input
      let packetBound := indexedPacketOriginalSourceBudget
        P L packetConstant packetExponent S
      let answerBound := guardedScalarAnswerSourceBudget
        P L S
      let stackBound := 2 * (S *
        (completedPacketRecordSourceBudget P L S + 1) + 1)
      let frameBound := 2 * packetBound +
        sumConstant * (packetBound + 1) ^ sumExponent
      guardedScalarStateBitBudget d S stackBound
        frameBound answerBound ≤ cap →
      ∃ returned : StackScalarRuntimeContext P L,
        (physicalGuardedScalarFromSourceProgram P L
          fallback operation).run
            (cap, (input, (stack,
              (level, (pre, colour))))) =
          (cap,
            ([],
              (returned, some
                (suffixMarginal (rawListWeight L input)
                  level (pre ++ [colour]))))) := by
  obtain ⟨packetConstant, packetExponent, hpacket⟩ :=
    guardedScalarStepByteResources_of_answerResources
      P L fallback operation
  obtain ⟨sumConstant, sumExponent, hsumOutput⟩ :=
    P.fieldListSum.outputSize
  refine ⟨packetConstant, packetExponent,
    sumConstant, sumExponent, ?_⟩
  intro input stack hvalid hdepth hrecords level pre colour
    hlevel hcount cap
  dsimp only
  intro hcap
  let S := (checkedRawCSPBitEncoding L).size input
  let packetBound := indexedPacketOriginalSourceBudget
    P L packetConstant packetExponent S
  let answerBound := guardedScalarAnswerSourceBudget P L S
  let stackBound := 2 * (S *
    (completedPacketRecordSourceBudget P L S + 1) + 1)
  let frameBound := 2 * packetBound +
    sumConstant * (packetBound + 1) ^ sumExponent
  let step := guardedScalarControllerStepProgram P L
    fallback operation
  let initial : GuardedScalarControllerState P L :=
    ([], ((input, (stack, (level, (pre, colour)))), none))
  let markers : List Unit :=
    List.replicate (2 * (level + 1)) ()
  have hinitial : GuardedScalarRuntimeByteInvariant P L
      fallback operation input packetBound answerBound
        initial :=
    guardedScalarRuntimeByteInvariant_initial P L fallback
      operation input stack level pre colour packetBound
        answerBound hvalid hdepth hrecords hcount
  have hstateAfter (consumed : List Unit) :
      GuardedScalarRuntimeByteInvariant P L fallback
        operation input packetBound answerBound
          (stateAfter
            (guardedScalarControllerStepClient P L
              step).run initial consumed) := by
    induction consumed using List.reverseRecOn with
    | nil => simpa using hinitial
    | append_singleton before marker ih =>
        rw [stateAfter_append_singleton,
          guardedScalarControllerStepClient_run,
          guardedScalarControllerStepProgram_run]
        apply guardedScalarControllerStep_runtimeByteInvariant
          P L fallback operation input packetBound
            answerBound _ ih
        exact hpacket input answerBound _ ih
          (guardedScalarAnswerStepByteResources_of_exactReturns
            P L fallback input _
              (guardedScalarSemanticPath_exactReturnResources
                P L fallback operation input stack hvalid
                  (level, (pre, colour)) hcount hlevel _
                  (guardedScalarSemanticPath_reached P L
                    fallback operation input stack hvalid
                      level pre colour hlevel hcount
                      before)))
  have hprefix : ∀ consumed remaining,
      markers = consumed ++ remaining →
      (guardedScalarControllerStateEncoding P L).size
        (stateAfter
          (guardedScalarControllerStepClient P L step).run
          initial consumed) ≤ cap := by
    intro consumed remaining _
    exact (guardedScalarByteInvariant_size_le P L input
      packetBound sumConstant sumExponent answerBound
        hsumOutput _
        (guardedScalarRuntimeByteInvariant_to_byteInvariant
          P L fallback operation input packetBound
            answerBound _ (hstateAfter consumed))).trans hcap
  have hmarkers : markers.length =
      2 * (level + 1) := by
    simp only [markers, List.length_replicate]
  obtain ⟨returned, hphysical⟩ :=
    physicalCappedGuardedScalarController_exact P L
      fallback operation input stack hvalid level pre
        colour hlevel hcount cap markers hmarkers hprefix
  refine ⟨returned, ?_⟩
  have hvars : input.val.variableCount ≤ S := by
    have hraw :=
      input.val.variableCount_le_complexityBitEncoding_size
    change input.val.variableCount ≤ S
    exact hraw
  have hlevelBits : level ≤ S :=
    (hlevel.trans hdepth).trans hvars
  have hmarkerCap : 2 * (level + 1) ≤ cap :=
    (guardedScalarStateBitBudget_markers_le d S stackBound
      frameBound answerBound level hlevelBits).trans hcap
  rw [physicalGuardedScalarFromSourceProgram_run,
    min_eq_left hmarkerCap]
  exact hphysical

end SymPlGH.Problem.CaiChen
