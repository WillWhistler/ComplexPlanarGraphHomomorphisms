module

public import SymPlGH.Reduction.StructuredAdaptiveFiniteQueryComposition
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Conditional

/-!
# One costed adaptive replay step

The outer strategy sees its source and already recovered middle-answer
batches. One new final-answer batch is split and recovered by the
inner structured finite query. A missing outer query leaves the state
unchanged. This local step is a standard polynomial-time TM2 program;
the all-input iterated fold needs a source-paid state-size cap.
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

/-- Direct oracle batches as a structured identity query list. -/
noncomputable def directBatchStructuredFiniteQuery :
    StructuredFiniteQuery
      (listBitEncoding middleEncoding) middleEncoding
      (listBitEncoding middleValueEncoding) middleValueEncoding
      (fun queries : List Middle => queries.map middle) middle where
  toFiniteQuery := directBatchFiniteQuery middle
  queryProgram := Program.identity (listBitEncoding middleEncoding)
  recoveryProgram := projectSecond (listBitEncoding middleEncoding)
    (listBitEncoding middleValueEncoding)
  queryProgram_run := fun _ => rfl
  recoveryProgram_run := fun _ => rfl

/-- The costed lift of one entire outer query batch through the inner
finite-query reduction. -/
noncomputable def StructuredFiniteQuery.innerBatchStructured
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last) :
    StructuredFiniteQuery
      (listBitEncoding middleEncoding) lastEncoding
      (listBitEncoding middleValueEncoding) lastValueEncoding
      (fun queries : List Middle => queries.map middle) last :=
  inner.comp (directBatchStructuredFiniteQuery
    (middleEncoding := middleEncoding)
    (middleValueEncoding := middleValueEncoding)
    (middle := middle))

/-- One physical TM2 step of replaying a final-answer batch into the
outer strategy's middle-answer history. -/
noncomputable def structuredAdaptiveReplayStepProgram
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last) :
    Program
      ((Source × List (List MiddleValue)) × List LastValue)
      (Source × List (List MiddleValue))
      (prodBitEncoding
        (prodBitEncoding sourceEncoding
          (listBitEncoding (listBitEncoding middleValueEncoding)))
        (listBitEncoding lastValueEncoding))
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding middleValueEncoding))) := by
  let H := listBitEncoding (listBitEncoding middleValueEncoding)
  let V := listBitEncoding lastValueEncoding
  let Q := listBitEncoding middleEncoding
  let S := prodBitEncoding sourceEncoding H
  let old : Program ((Source × List (List MiddleValue)) × List LastValue)
      (Source × List (List MiddleValue))
      (prodBitEncoding S V) S := projectFirst S V
  let next := outer.nextProgram.comp old
  let queries := (optionGetD Q []).comp next
  let answers := projectSecond S V
  let recovered := (inner.innerBatchStructured).recoveryProgram.comp
    (queries.fanout answers)
  let previous := (projectSecond sourceEncoding H).comp old
  let appended := (appendSingletonFramedList
    (listBitEncoding middleValueEncoding)).comp
      (previous.fanout recovered)
  let sourceWord := (projectFirst sourceEncoding H).comp old
  let newState := sourceWord.fanout appended
  let present := (optionIsSome Q).comp next
  exact (selectByBool S).comp
    (present.fanout (newState.fanout old))

/-- The physical step computes precisely one semantic replay
transition, including the halted branch. -/
theorem structuredAdaptiveReplayStepProgram_run
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (state : Source × List (List MiddleValue))
    (answers : List LastValue) :
    (structuredAdaptiveReplayStepProgram outer inner).run
      (state, answers) =
      match outer.next state with
      | none => state
      | some queries =>
          (state.1, state.2 ++
            [(AdaptiveFiniteQuery.innerBatch inner.toFiniteQuery).recover
              queries answers]) := by
  rw [← outer.nextProgram_run state]
  cases hnext : outer.nextProgram.run state with
  | none =>
      simp [structuredAdaptiveReplayStepProgram,
        directBatchStructuredFiniteQuery,
        StructuredFiniteQuery.innerBatchStructured,
        hnext]
  | some queries =>
      simp only [structuredAdaptiveReplayStepProgram,
        Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run,
        optionIsSome_run, optionGetD_run,
        selectByBool_run, appendSingletonFramedList_run,
        hnext, Option.isSome_some, ↓reduceIte,
        Option.getD_some]
      have hrun :=
        (inner.innerBatchStructured).recoveryProgram_run
          (queries, answers)
      change (inner.innerBatchStructured).recoveryProgram.run
          (queries, answers) =
        (AdaptiveFiniteQuery.innerBatch inner.toFiniteQuery).recover
          queries answers at hrun
      rw [hrun]

end SymPlGH.Reduction.Exact
