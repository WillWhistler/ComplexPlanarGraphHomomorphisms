module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFirstPhysicalNumericStep
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# The paid physical equality trace

One TM2 tick prints the new numeric CSP, the complete physical
rotation word, and the accumulated distinct-fusion count. A unit
marker is just a clock; the scanner chooses the actual first equality
row from the current numeric source on each tick.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev R_booleanCSPRightEqualityPhysicalPaidTrace := RawInstance.complexityBitEncoding
abbrev C_booleanCSPRightEqualityPhysicalPaidTrace := numericCodeBitEncoding
abbrev I_booleanCSPRightEqualityPhysicalPaidTrace := prodBitEncoding R_booleanCSPRightEqualityPhysicalPaidTrace C_booleanCSPRightEqualityPhysicalPaidTrace
abbrev N_booleanCSPRightEqualityPhysicalPaidTrace := natBitEncoding
abbrev B_booleanCSPRightEqualityPhysicalPaidTrace := boolBitEncoding
abbrev S_booleanCSPRightEqualityPhysicalPaidTrace := rightEqualityPhysicalFoldStateBitEncoding

/-- One paid counted physical tick. -/
noncomputable def rightEqualityPhysicalCountStepProgram
    (equalityLabel : ℕ) :
    Program ((RawInstance × NumericCode) × ℕ)
      ((RawInstance × NumericCode) × ℕ) S_booleanCSPRightEqualityPhysicalPaidTrace S_booleanCSPRightEqualityPhysicalPaidTrace := by
  let payload := projectFirst I_booleanCSPRightEqualityPhysicalPaidTrace N_booleanCSPRightEqualityPhysicalPaidTrace
  let count := projectSecond I_booleanCSPRightEqualityPhysicalPaidTrace N_booleanCSPRightEqualityPhysicalPaidTrace
  let next := (rightEqualityFirstPhysicalNumericStepProgram equalityLabel).comp payload
  let nextPayload := (projectFirst I_booleanCSPRightEqualityPhysicalPaidTrace B_booleanCSPRightEqualityPhysicalPaidTrace).comp next
  let increment := boolToNatProgram.comp ((projectSecond I_booleanCSPRightEqualityPhysicalPaidTrace B_booleanCSPRightEqualityPhysicalPaidTrace).comp next)
  exact nextPayload.fanout (add.comp (count.fanout increment))

/-- The physical count step program performs one erasure and counts it. -/
@[simp] theorem rightEqualityPhysicalCountStepProgram_run
    (equalityLabel : ℕ)
    (state : (RawInstance × NumericCode) × ℕ) :
    (rightEqualityPhysicalCountStepProgram equalityLabel).run state =
      let next := (rightEqualityFirstPhysicalNumericStepProgram
        equalityLabel).run state.1
      (next.1, state.2 + next.2.toNat) := rfl

/-- The paid tick on a certified source is the numeric projection of
the exact proof-carrying physical surgery. -/
theorem rightEqualityPhysicalCountStepProgram_source
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (state : FixedLanguageRawPlanarIncidenceSource P L × ℕ) :
    let result := rightEqualityPhysicalCountStep P L data hplane state
    (rightEqualityPhysicalCountStepProgram data.label.val).run
      ((state.1.val.1, state.1.val.2.toNumeric), state.2) =
        ((result.1.val.1, result.1.val.2.toNumeric), result.2) := by
  have hstep := rightEqualityFirstPhysicalNumericStepProgram_source
    P L data hplane state.1
  simp only [rightEqualityPhysicalCountStepProgram_run,
    rightEqualityPhysicalCountStep]
  exact congrArg (fun x : (RawInstance × NumericCode) × Bool =>
    (x.1, state.2 + x.2.toNat)) hstep

/-- The paid marker client ignores its unit value. -/
noncomputable def rightEqualityPhysicalMarkerStepProgram
    (equalityLabel : ℕ) :
    Program ((((RawInstance × NumericCode) × ℕ) × Unit))
      ((RawInstance × NumericCode) × ℕ)
      (prodBitEncoding S_booleanCSPRightEqualityPhysicalPaidTrace unitBitEncoding) S_booleanCSPRightEqualityPhysicalPaidTrace :=
  (rightEqualityPhysicalCountStepProgram equalityLabel).comp
    (projectFirst S_booleanCSPRightEqualityPhysicalPaidTrace unitBitEncoding)

/-- The physical marker step program performs one counted erasure. -/
@[simp] theorem rightEqualityPhysicalMarkerStepProgram_run
    (equalityLabel : ℕ)
    (state : (RawInstance × NumericCode) × ℕ)
    (marker : Unit) :
    (rightEqualityPhysicalMarkerStepProgram equalityLabel).run
      (state, marker) =
        (rightEqualityPhysicalCountStepProgram equalityLabel).run state :=
  rfl

/-- The ordinary paid physical trace before a size cap is applied. -/
noncomputable def rightEqualityPhysicalPaidTrace
    (equalityLabel : ℕ)
    (state : (RawInstance × NumericCode) × ℕ)
    (markers : List Unit) : (RawInstance × NumericCode) × ℕ :=
  stateAfter (rightEqualityPhysicalMarkerStepProgram equalityLabel).run
    state markers

/-- The physical trace of no markers is the initial state. -/
@[simp] theorem rightEqualityPhysicalPaidTrace_nil
    (equalityLabel : ℕ)
    (state : (RawInstance × NumericCode) × ℕ) :
    rightEqualityPhysicalPaidTrace equalityLabel state [] = state := rfl

/-- The physical trace of a marker followed by more markers performs one step and continues. -/
@[simp] theorem rightEqualityPhysicalPaidTrace_cons
    (equalityLabel : ℕ)
    (state : (RawInstance × NumericCode) × ℕ)
    (marker : Unit) (tail : List Unit) :
    rightEqualityPhysicalPaidTrace equalityLabel state (marker :: tail) =
      rightEqualityPhysicalPaidTrace equalityLabel
        ((rightEqualityPhysicalCountStepProgram equalityLabel).run state)
        tail := rfl

/-- On every certified physical prefix, paid code, rotation word and
count agree with the proof-carrying source trace. -/
theorem rightEqualityPhysicalPaidTrace_source
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L)
    (count : ℕ) (markers : List Unit) :
    let result := rightEqualityPhysicalTrace P L data hplane
      (input, count) markers
    rightEqualityPhysicalPaidTrace data.label.val
      ((input.val.1, input.val.2.toNumeric), count) markers =
        ((result.1.val.1, result.1.val.2.toNumeric), result.2) := by
  induction markers generalizing input count with
  | nil => rfl
  | cons marker tail ih =>
      rw [rightEqualityPhysicalPaidTrace_cons,
        rightEqualityPhysicalTrace_cons]
      have hstep :
          (rightEqualityPhysicalCountStepProgram data.label.val).run
            ((input.val.1, input.val.2.toNumeric), count) =
          (((rightEqualityPhysicalCountStep P L data hplane
              (input, count)).1.val.1,
            (rightEqualityPhysicalCountStep P L data hplane
              (input, count)).1.val.2.toNumeric),
            (rightEqualityPhysicalCountStep P L data hplane
              (input, count)).2) :=
        rightEqualityPhysicalCountStepProgram_source P L data
          hplane (input, count)
      rw [hstep]
      exact ih (rightEqualityPhysicalCountStep P L data hplane
        (input, count)).1
        (rightEqualityPhysicalCountStep P L data hplane
          (input, count)).2

end SymPlGH.Bridge
