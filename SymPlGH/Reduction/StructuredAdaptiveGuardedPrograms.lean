module

public import SymPlGH.Reduction.StructuredAdaptiveCappedReplay
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Guarded adaptive substitution programs

The cap keeps replay polynomial on arbitrary answer histories. The
next-query program physically reconstructs earlier middle answers,
runs the outer next-query machine and maps its optional batch through
the inner finite-query writer. The final recovery uses the same
guarded replay and the outer recovery machine.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH
open SymPlGH.Complexity.Structured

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

/-- The next final-oracle batch, guarded by the source-paid replay
cap on malformed prior-answer histories. -/
noncomputable def structuredAdaptiveGuardedNextProgram
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (capPolynomial : Polynomial ℕ) (resetSource : Source) :
    Program (Source × List (List LastValue)) (Option (List Last))
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding lastValueEncoding)))
      (optionBitEncoding (listBitEncoding lastEncoding)) := by
  let B := listBitEncoding (listBitEncoding lastValueEncoding)
  let H := listBitEncoding (listBitEncoding middleValueEncoding)
  let I := prodBitEncoding sourceEncoding B
  let sourceWord : Program (Source × List (List LastValue)) Source
      I sourceEncoding := projectFirst sourceEncoding B
  let history := structuredAdaptiveCappedReplayProgram outer inner
    capPolynomial resetSource
  let outerQueries := outer.nextProgram.comp (sourceWord.fanout history)
  let innerQueries := (inner.innerBatchStructured).queryProgram
  exact (mapOptionProgram innerQueries []).comp outerQueries

/-- The guarded next program returns the inner queries of the outer next batch for the capped
    replay history. -/
@[simp] theorem structuredAdaptiveGuardedNextProgram_run
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (capPolynomial : Polynomial ℕ) (resetSource : Source)
    (input : Source × List (List LastValue)) :
    (structuredAdaptiveGuardedNextProgram outer inner
      capPolynomial resetSource).run input =
      (outer.next (input.1,
        (structuredAdaptiveCappedReplayProgram outer inner
          capPolynomial resetSource).run input)).map
          (fun queries => queries.flatMap inner.queries) := by
  rw [structuredAdaptiveGuardedNextProgram, Program.comp_run,
    mapOptionProgram_run, Program.comp_run,
    outer.nextProgram_run]
  simp only [Program.fanout_run, projectFirst_run]
  congr 1

/-- Final recovery after guarded replay of the complete final-answer
history. -/
noncomputable def structuredAdaptiveGuardedRecoveryProgram
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (capPolynomial : Polynomial ℕ) (resetSource : Source) :
    Program (Source × List (List LastValue)) SourceValue
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding lastValueEncoding)))
      sourceValueEncoding := by
  let B := listBitEncoding (listBitEncoding lastValueEncoding)
  let I := prodBitEncoding sourceEncoding B
  let sourceWord : Program (Source × List (List LastValue)) Source
      I sourceEncoding := projectFirst sourceEncoding B
  let history := structuredAdaptiveCappedReplayProgram outer inner
    capPolynomial resetSource
  exact outer.recoveryProgram.comp (sourceWord.fanout history)

/-- The guarded recovery program applies the outer recovery to the capped replay history. -/
@[simp] theorem structuredAdaptiveGuardedRecoveryProgram_run
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (capPolynomial : Polynomial ℕ) (resetSource : Source)
    (input : Source × List (List LastValue)) :
    (structuredAdaptiveGuardedRecoveryProgram outer inner
      capPolynomial resetSource).run input =
      outer.recover (input.1,
        (structuredAdaptiveCappedReplayProgram outer inner
          capPolynomial resetSource).run input) := by
  rw [structuredAdaptiveGuardedRecoveryProgram, Program.comp_run,
    outer.recoveryProgram_run]
  simp only [Program.fanout_run, projectFirst_run]

end SymPlGH.Reduction.Exact
