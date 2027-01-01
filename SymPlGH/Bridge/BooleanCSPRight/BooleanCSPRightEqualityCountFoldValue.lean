module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCountStep
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Exact accumulated value of the equality scanner

Each paid tick deletes the current first literal EQ₂ occurrence and
updates an isolate counter. The fold invariant is valid for arbitrary
marker words, including markers after all equality rows are gone.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev BooleanCSPRightEqualityCountFoldValue.R := RawInstance.complexityBitEncoding
open BooleanCSPRightEqualityCountFoldValue
abbrev N_booleanCSPRightEqualityCountFoldValue := natBitEncoding
abbrev BooleanCSPRightEqualityCountFoldValue.S := prodBitEncoding R N_booleanCSPRightEqualityCountFoldValue

/-- A paid marker step for the counted numeric deletion. -/
noncomputable def rightEqualityCountMarkerStepProgram
    (equalityLabel : ℕ) : Program ((RawInstance × ℕ) × Unit)
      (RawInstance × ℕ) (prodBitEncoding S unitBitEncoding) S :=
  (rightEqualityCountStepProgram equalityLabel).comp
    (projectFirst S unitBitEncoding)

/-- The count marker step program performs one count step. -/
@[simp] theorem rightEqualityCountMarkerStepProgram_run
    (equalityLabel : ℕ) (state : RawInstance × ℕ)
    (marker : Unit) :
    (rightEqualityCountMarkerStepProgram equalityLabel).run
      (state, marker) = rightEqualityCountStep equalityLabel state := rfl

/-- The ordinary counted numeric trace on an actual marker word. -/
noncomputable def rightEqualityCountTrace (equalityLabel : ℕ)
    (state : RawInstance × ℕ) (markers : List Unit) :
    RawInstance × ℕ :=
  stateAfter (rightEqualityCountMarkerStepProgram equalityLabel).run
    state markers

/-- The count trace of no markers is the initial state. -/
@[simp] theorem rightEqualityCountTrace_nil
    (equalityLabel : ℕ) (state : RawInstance × ℕ) :
    rightEqualityCountTrace equalityLabel state [] = state := rfl

/-- One tick of the equality-count trace processes the head marker and continues on the tail. -/
@[simp] theorem rightEqualityCountTrace_cons
    (equalityLabel : ℕ) (state : RawInstance × ℕ)
    (marker : Unit) (tail : List Unit) :
    rightEqualityCountTrace equalityLabel state (marker :: tail) =
      rightEqualityCountTrace equalityLabel
        (rightEqualityCountStep equalityLabel state) tail := rfl

/-- The corrected value invariant holds throughout an arbitrarily
long counted scan, including idle ticks after the last equality row. -/
theorem rightEqualityCountTrace_value_invariant
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (source : RawInstance) (hsource :
      source.WellFormed L.toIndexedArityFamily)
    (count : ℕ) (baseValue : K)
    (hvalue : (source.denoteWeighted L hsource).partitionFunction =
      (2 : K) ^ count * baseValue)
    (markers : List Unit) :
    let final := rightEqualityCountTrace data.label.val
      (source, count) markers
    ∃ hfinal : final.1.WellFormed L.toIndexedArityFamily,
      (final.1.denoteWeighted L hfinal).partitionFunction =
        (2 : K) ^ final.2 * baseValue := by
  induction markers generalizing source count with
  | nil =>
      exact ⟨hsource, hvalue⟩
  | cons marker tail ih =>
      let next := rightEqualityFirstRawNumericStep data.label.val source
      obtain ⟨hnext, hnextValue⟩ :=
        rightEqualityFirstRawNumericStep_value_total L data source hsource
      have hstep : rightEqualityCountStep data.label.val (source, count) =
          (next.1, count + next.2.toNat) := rfl
      have hnextBase :
          (next.1.denoteWeighted L hnext).partitionFunction =
            (2 : K) ^ (count + next.2.toNat) * baseValue := by
        calc
          _ = (2 : K) ^ next.2.toNat *
                (source.denoteWeighted L hsource).partitionFunction :=
              hnextValue
          _ = (2 : K) ^ next.2.toNat *
                ((2 : K) ^ count * baseValue) := by rw [hvalue]
          _ = (2 : K) ^ (count + next.2.toNat) * baseValue := by
              rw [pow_add]
              ac_rfl
      simpa [rightEqualityCountTrace_cons, hstep] using
        ih next.1 hnext (count + next.2.toNat) hnextBase

/-- Starting with counter zero, the final code's value is the
original value times exactly `2^finalCount`. -/
theorem rightEqualityCountTrace_value
    {K : Type} [CommSemiring K]
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (source : RawInstance)
    (hsource : source.WellFormed L.toIndexedArityFamily)
    (markers : List Unit) :
    let final := rightEqualityCountTrace data.label.val
      (source, 0) markers
    ∃ hfinal : final.1.WellFormed L.toIndexedArityFamily,
      (final.1.denoteWeighted L hfinal).partitionFunction =
        (2 : K) ^ final.2 *
          (source.denoteWeighted L hsource).partitionFunction := by
  apply rightEqualityCountTrace_value_invariant L data source hsource
    0 (source.denoteWeighted L hsource).partitionFunction
  simp

end SymPlGH.Bridge
