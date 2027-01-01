module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFirstRawValue
public import SymPlGH.Complexity.Structured.BooleanNumericRows
public import SymPlGH.Complexity.Structured.Natural

/-!
# One source-paid equality deletion with its isolate count

The counter increases exactly when the two ordered equality ports
name different variables. The numeric writer retains the second
variable slot, so this counter records the exact power of two in the
partition-value correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev BooleanCSPRightEqualityCountStep.R := RawInstance.complexityBitEncoding
open BooleanCSPRightEqualityCountStep
abbrev N_booleanCSPRightEqualityCountStep := natBitEncoding
abbrev BooleanCSPRightEqualityCountStep.S := prodBitEncoding R N_booleanCSPRightEqualityCountStep

/-- One total numeric deletion and the number of distinct-endpoint
deletions seen so far. -/
def rightEqualityCountStep (equalityLabel : ℕ)
    (state : RawInstance × ℕ) : RawInstance × ℕ :=
  let next := rightEqualityFirstRawNumericStep equalityLabel state.1
  (next.1, state.2 + next.2.toNat)

/-- A standard-TM2 implementation of the counted first-row scanner. -/
noncomputable def rightEqualityCountStepProgram
    (equalityLabel : ℕ) : Program (RawInstance × ℕ)
      (RawInstance × ℕ) S S := by
  let source := projectFirst R N_booleanCSPRightEqualityCountStep
  let count := projectSecond R N_booleanCSPRightEqualityCountStep
  let next := (rightEqualityFirstRawNumericStepProgram equalityLabel).comp
    source
  let nextCode := (projectFirst R boolBitEncoding).comp next
  let increment := boolToNatProgram.comp
    ((projectSecond R boolBitEncoding).comp next)
  exact (nextCode.fanout (add.comp (count.fanout increment))).transport
    (rightEqualityCountStep equalityLabel) (by
      intro state
      simp [rightEqualityCountStep, source, count, next,
        nextCode, increment])

/-- The count step program computes the count step. -/
@[simp] theorem rightEqualityCountStepProgram_run
    (equalityLabel : ℕ) (state : RawInstance × ℕ) :
    (rightEqualityCountStepProgram equalityLabel).run state =
      rightEqualityCountStep equalityLabel state := rfl

/-- No matching row leaves both the numeric code and count unchanged. -/
theorem rightEqualityCountStep_absent
    (equalityLabel : ℕ) (state : RawInstance × ℕ)
    (habsent : state.1.constraints.length ≤
      rightEqualityFirstRawIndex equalityLabel state.1) :
    rightEqualityCountStep equalityLabel state = state := by
  have hnot : ¬ rightEqualityFirstRawIndex equalityLabel state.1 <
      state.1.constraints.length := Nat.not_lt.mpr habsent
  simp [rightEqualityCountStep, rightEqualityFirstRawNumericStep, hnot]

/-- The first-row writer preserves all future rows' well-formedness.
Its value factor is one for a self-row and two for distinct variables. -/
theorem rightEqualityFirstRawNumericStep_value_total
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    let next := rightEqualityFirstRawNumericStep data.label.val code
    ∃ hnext : next.1.WellFormed L.toIndexedArityFamily,
      (next.1.denoteWeighted L hnext).partitionFunction =
        (2 : K) ^ next.2.toNat *
          (code.denoteWeighted L hwell).partitionFunction := by
  by_cases hfound : rightEqualityFirstRawIndex data.label.val code <
      code.constraints.length
  · obtain ⟨hnext, hvalue⟩ :=
      rightEqualityFirstRawNumericStep_value L data code hwell hfound
    refine ⟨hnext, ?_⟩
    simpa [Bool.toNat, pow_one] using hvalue
  · have hstep : rightEqualityFirstRawNumericStep data.label.val code =
        (code, false) := by
      simp [rightEqualityFirstRawNumericStep, hfound]
    refine ⟨hstep ▸ hwell, ?_⟩
    simp [hstep]

end SymPlGH.Bridge
