module

public import SymPlGH.Reduction.StructuredAdaptiveReplayStep
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval

/-!
# Source-paid adaptive replay fold

A fixed natural polynomial is evaluated on the public source's
encoded length and printed in unary. The capped threaded fold then
replays the final-answer batches through the proved one-step TM2.
Every malformed input runs in polynomial time. If the displayed
middle-answer prefixes fit the cap, the output is the exact semantic
replay history.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Source Middle Last SourceValue MiddleValue LastValue : Type}
variable {sourceEncoding : BitEncoding Source}
variable {middleEncoding : BitEncoding Middle}
variable {lastEncoding : BitEncoding Last}
variable {sourceValueEncoding : BitEncoding SourceValue}
variable {middleValueEncoding : BitEncoding MiddleValue}
variable {lastValueEncoding : BitEncoding LastValue}
variable {source : Source → SourceValue}
variable {middle : Middle → MiddleValue}
variable {last : Last → LastValue}

/-- The ordinary physical step fold is the semantic answer-history
replay at every complete input prefix. -/
theorem structuredAdaptiveReplayStep_stateAfter
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (input : Source) (batches : List (List LastValue)) :
    stateAfter (structuredAdaptiveReplayStepProgram outer inner).run
        (input, []) batches =
      (input, outer.toAdaptiveFiniteQuery.replayHistory
        inner.toFiniteQuery input batches) := by
  induction batches using List.reverseRecOn with
  | nil => rfl
  | append_singleton before answers ih =>
      rw [stateAfter_append_singleton, ih,
        structuredAdaptiveReplayStepProgram_run,
        AdaptiveFiniteQuery.replayHistory_append_one]
      cases outer.toAdaptiveFiniteQuery.next
        (input, outer.toAdaptiveFiniteQuery.replayHistory
          inner.toFiniteQuery input before) <;> rfl

/-- A complete standard-TM2 replay program with a physical unary
state cap. The polynomial is fixed when constructing the machine.
The reset source is used only if a malformed answer transcript makes
an intermediate state exceed the cap. -/
noncomputable def structuredAdaptiveCappedReplayProgram
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (capPolynomial : Polynomial ℕ) (resetSource : Source) :
    Program (Source × List (List LastValue))
      (List (List MiddleValue))
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding lastValueEncoding)))
      (listBitEncoding (listBitEncoding middleValueEncoding)) := by
  let H := listBitEncoding (listBitEncoding middleValueEncoding)
  let V := listBitEncoding lastValueEncoding
  let B := listBitEncoding V
  let I := prodBitEncoding sourceEncoding B
  let S := prodBitEncoding sourceEncoding H
  let sourceWord : Program (Source × List (List LastValue)) Source
      I sourceEncoding := projectFirst sourceEncoding B
  let entries : Program (Source × List (List LastValue))
      (List (List LastValue)) I B := projectSecond sourceEncoding B
  let cap : Program (Source × List (List LastValue)) ℕ
      I unaryNatBitEncoding :=
    (fixedNaturalPolynomialEval capPolynomial).comp
      ((physicalEncodingSizeUnary sourceEncoding).comp sourceWord)
  let initial : Program (Source × List (List LastValue))
      (Source × List (List MiddleValue)) I S :=
    sourceWord.fanout (constant I H [])
  let packed := cap.fanout initial
  let folded := (cappedThreadFold S V
      (structuredAdaptiveReplayStepProgram outer inner)
      (resetSource, [])).comp (packed.fanout entries)
  exact (projectSecond sourceEncoding H).comp
    ((projectSecond unaryNatBitEncoding S).comp folded)

/-- Whenever every displayed ordinary prefix fits the source-paid
cap, the physical fold agrees with semantic adaptive replay. -/
theorem structuredAdaptiveCappedReplayProgram_run_of_prefixBound
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (capPolynomial : Polynomial ℕ) (resetSource input : Source)
    (batches : List (List LastValue))
    (hprefix : ∀ consumed remaining,
      batches = consumed ++ remaining →
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding middleValueEncoding))).size
        (input, outer.toAdaptiveFiniteQuery.replayHistory
          inner.toFiniteQuery input consumed) ≤
        capPolynomial.eval (sourceEncoding.size input)) :
    (structuredAdaptiveCappedReplayProgram outer inner
      capPolynomial resetSource).run (input, batches) =
      outer.toAdaptiveFiniteQuery.replayHistory
        inner.toFiniteQuery input batches := by
  let H := listBitEncoding (listBitEncoding middleValueEncoding)
  let V := listBitEncoding lastValueEncoding
  let S := prodBitEncoding sourceEncoding H
  let cap := capPolynomial.eval (sourceEncoding.size input)
  have hfold := cappedThreadFold_run_of_prefixBound S V
    (structuredAdaptiveReplayStepProgram outer inner)
    (resetSource, []) (input, []) cap batches (by
      intro consumed remaining heq
      rw [structuredAdaptiveReplayStep_stateAfter]
      exact hprefix consumed remaining heq)
  change (cappedThreadFold S V
      (structuredAdaptiveReplayStepProgram outer inner)
      (resetSource, [])).run ((cap, (input, [])), batches) |>.2.2 = _
  rw [hfold, foldWords_eq_stateAfter,
    structuredAdaptiveReplayStep_stateAfter]

end SymPlGH.Reduction.Exact
