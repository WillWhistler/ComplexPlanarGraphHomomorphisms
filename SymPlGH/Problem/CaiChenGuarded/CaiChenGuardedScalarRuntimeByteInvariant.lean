module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarReachedStateCap
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedPivotCallRun

/-!
# One-step byte invariant for the guarded scalar controller

The source and completed packet stack remain fixed while the
controller descends and returns. A call balance supplies the space
for each pushed frame and extended prefix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Source, exact packet-stack, byte, and call-balance resources for
one scalar-controller state. -/
def GuardedScalarRuntimeByteInvariant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (packetBound answerBound : ℕ)
    (state : GuardedScalarControllerState P L) : Prop :=
  ∃ (frames : List (StackScalarReturnFrame P))
      (stack : OriginalMarginalPacketStack P L)
      (level : ℕ) (pre : List (Fin d))
      (colour : Fin d) (answer : Option P.K),
    state = (frames,
      ((input, (stack, (level, (pre, colour)))),
        answer)) ∧
    IsValidOriginalMarginalPacketStack P L fallback
      operation input stack ∧
    stack.length ≤ input.val.variableCount ∧
    (∀ record ∈ stack,
      (originalMarginalPacketRecordEncoding P L).size
        record ≤ completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input)) ∧
    (pre.length + 1) + level = input.val.variableCount ∧
    frames.length + level ≤ input.val.variableCount ∧
    (∀ frame ∈ frames,
      ∃ (pivot : Fin d) (vector : List P.K),
        frame = ((pivot, vector), vector.sum) ∧
        (optionBitEncoding
          (prodBitEncoding (finBitEncoding d)
            (listBitEncoding P.bitEncoding))).size
              (some (pivot, vector)) ≤ packetBound) ∧
    (∀ value : P.K, answer = some value →
      P.bitEncoding.size value ≤ answerBound)

/-- The balanced runtime resource implies the complete
source-relative controller-state byte predicate. -/
theorem guardedScalarRuntimeByteInvariant_to_byteInvariant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (packetBound answerBound : ℕ)
    (state : GuardedScalarControllerState P L)
    (h : GuardedScalarRuntimeByteInvariant P L fallback
      operation input packetBound answerBound state) :
    GuardedScalarByteInvariant P L input packetBound
      answerBound state := by
  obtain ⟨frames, stack, level, pre, colour, answer,
    rfl, _hvalid, hdepth, hrecords, hcount, hbalance,
    hframes, hanswer⟩ := h
  refine ⟨frames, stack, level, pre, colour, answer,
    rfl, hdepth, hrecords, ?_, ?_, ?_, hframes, hanswer⟩
  all_goals omega

/-- Field-word obligations at one physical transition. Packet
provenance refers to the actual selected packet word. -/
def GuardedScalarStepByteResources
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (packetBound answerBound : ℕ)
    (state : GuardedScalarControllerState P L) : Prop :=
  ∀ (frames : List (StackScalarReturnFrame P))
      (stack : OriginalMarginalPacketStack P L)
      (level : ℕ) (pre : List (Fin d))
      (colour : Fin d) (answer : Option P.K),
    state = (frames,
      ((input, (stack, (level, (pre, colour)))),
        answer)) →
    (∀ pivot vector,
      (stackIndexedNormalizedPacketProgram P L fallback
        operation).run
          (stack, (level - 1, pre ++ [colour])) =
            some (pivot, vector) →
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))).size
            (some (pivot, vector)) ≤ packetBound) ∧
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

/-- Every physical controller branch preserves the source, exact
packet stack, balance and byte envelope under its local printed-word
resources. -/
theorem guardedScalarControllerStep_runtimeByteInvariant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (packetBound answerBound : ℕ)
    (state : GuardedScalarControllerState P L)
    (hstate : GuardedScalarRuntimeByteInvariant P L
      fallback operation input packetBound answerBound
        state)
    (hresources : GuardedScalarStepByteResources P L
      fallback operation input packetBound answerBound
        state) :
    GuardedScalarRuntimeByteInvariant P L fallback
      operation input packetBound answerBound
        (guardedScalarControllerStep P L fallback
          operation state) := by
  obtain ⟨frames, stack, level, pre, colour, answer,
    rfl, hvalid, hdepth, hrecords, hcount, hbalance,
    hframes, hanswer⟩ := hstate
  obtain ⟨hpacket, hterminal, hzero, hresume⟩ :=
    hresources frames stack level pre colour answer rfl
  cases answer with
  | some value =>
      cases frames with
      | nil =>
          exact ⟨[], stack, level, pre, colour,
            some value, rfl, hvalid, hdepth, hrecords,
            hcount, hbalance, hframes, hanswer⟩
      | cons frame rest =>
          have hrest : ∀ remaining ∈ rest,
              ∃ (pivot : Fin d) (vector : List P.K),
                remaining = ((pivot, vector), vector.sum) ∧
                (optionBitEncoding
                  (prodBitEncoding (finBitEncoding d)
                    (listBitEncoding P.bitEncoding))).size
                    (some (pivot, vector)) ≤
                      packetBound := by
            intro remaining hmem
            exact hframes remaining (by simp [hmem])
          have hanswerNew :
              P.bitEncoding.size (value * frame.2) ≤
                answerBound :=
            hresume frame rest value rfl rfl
          refine ⟨rest, stack, level, pre, colour,
            some (value * frame.2), ?_, hvalid, hdepth,
            hrecords, hcount, ?_, hrest, ?_⟩
          · simp [guardedScalarControllerStep]
          · simp only [List.length_cons] at hbalance
            omega
          · intro result hresult
            cases hresult
            exact hanswerNew
  | none =>
      cases level with
      | zero =>
          have hanswerNew := hterminal rfl
          refine ⟨frames, stack, 0, pre, colour,
            some ((terminalStackScalarProgram P L
              fallback).run
                (input, (stack, (0, (pre, colour))))),
            ?_, hvalid, hdepth, hrecords, hcount,
            hbalance, hframes, ?_⟩
          · simp [guardedScalarControllerStep]
          · intro result hresult
            cases hresult
            exact hanswerNew
      | succ previous =>
          cases hselected :
              (stackIndexedNormalizedPacketProgram P L
                fallback operation).run
                  (stack, (previous,
                    pre ++ [colour])) with
          | none =>
              have hcall :=
                stackScalarGuardedPivotCallProgram_succ_none
                  P L fallback operation input stack
                    previous pre colour hselected
              refine ⟨frames, stack, previous + 1, pre,
                colour, some 0, ?_, hvalid, hdepth,
                hrecords, hcount, hbalance, hframes, ?_⟩
              · simp [guardedScalarControllerStep, hcall]
              · intro result hresult
                cases hresult
                exact hzero
          | some selected =>
              rcases selected with ⟨pivot, vector⟩
              have hcall :=
                stackScalarGuardedPivotCallProgram_succ_some
                  P L fallback operation input stack
                    previous pre colour pivot vector
                      hselected
              have hpacketNew :
                  (optionBitEncoding
                    (prodBitEncoding (finBitEncoding d)
                      (listBitEncoding P.bitEncoding))).size
                        (some (pivot, vector)) ≤
                          packetBound := by
                apply hpacket pivot vector
                simpa only [Nat.add_sub_cancel_right] using
                  hselected
              have hframesNew :
                  ∀ frame ∈
                    ((pivot, vector), vector.sum) :: frames,
                    ∃ (head : Fin d) (values : List P.K),
                      frame = ((head, values), values.sum) ∧
                      (optionBitEncoding
                        (prodBitEncoding (finBitEncoding d)
                          (listBitEncoding P.bitEncoding))).size
                            (some (head, values)) ≤
                              packetBound := by
                intro frame hmem
                rcases List.mem_cons.mp hmem with
                  hhead | htail
                · subst frame
                  exact ⟨pivot, vector, rfl, hpacketNew⟩
                · exact hframes frame htail
              refine ⟨((pivot, vector), vector.sum) ::
                frames, stack, previous, pre ++ [colour],
                pivot, none, ?_, hvalid, hdepth,
                hrecords, ?_, ?_, hframesNew, ?_⟩
              · simp [guardedScalarControllerStep, hcall]
              · simp only [List.length_append,
                  List.length_singleton] at *
                omega
              · simp only [List.length_cons] at *
                omega
              · intro result hresult
                cases hresult

/-- A fresh scalar query has no pending return frames or answer.
Its count equation supplies the initial frame balance. -/
theorem guardedScalarRuntimeByteInvariant_initial
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d)
    (packetBound answerBound : ℕ)
    (hvalid : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (hdepth : stack.length ≤ input.val.variableCount)
    (hrecords : ∀ record ∈ stack,
      (originalMarginalPacketRecordEncoding P L).size
        record ≤ completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input))
    (hcount : (pre.length + 1) + level =
      input.val.variableCount) :
    GuardedScalarRuntimeByteInvariant P L fallback
      operation input packetBound answerBound
        ([],
          ((input, (stack, (level, (pre, colour)))),
            none)) := by
  refine ⟨[], stack, level, pre, colour, none,
    rfl, hvalid, hdepth, hrecords, hcount, ?_, ?_, ?_⟩
  · simp only [List.length_nil, zero_add]
    omega
  · intro frame hmem
    simp at hmem
  · intro value hanswer
    cases hanswer

end SymPlGH.Problem.CaiChen
