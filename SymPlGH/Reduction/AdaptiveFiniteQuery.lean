module

public import SymPlGH.Reduction.FiniteQueryComposition
public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Encoding.Product
public import SymPlGH.Encoding.List

/-!
# Adaptive exact oracle queries

Each round chooses a finite batch after seeing all earlier exact
answer batches. A polynomial round budget and costed step programs
are recorded separately below. In particular, this interface does
not identify an adaptive Turing reduction with a truth-table query
list printed before any oracle answer is seen.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Exact answer batches produced by at most `rounds` adaptive steps.
Once the strategy returns `none`, the trace stops changing. -/
def adaptiveAnswerTrace
    {Source Query Answer : Type}
    (next : Source × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : Source) :
    ℕ → List (List Answer)
  | 0 => []
  | rounds + 1 =>
      let previous := adaptiveAnswerTrace next oracle input rounds
      match next (input, previous) with
      | none => previous
      | some queries => previous ++ [queries.map oracle]

/-- The semantic reduction contract for adaptive finite batches.
The round count can depend on the source word but is fixed before
oracle answers are read. -/
structure AdaptiveFiniteQuery
    {Source Query SourceValue Answer : Type}
    (source : Source → SourceValue)
    (oracle : Query → Answer) where
  next : Source × List (List Answer) → Option (List Query)
  recover : Source × List (List Answer) → SourceValue
  rounds : Source → ℕ
  correct : ∀ input,
    recover (input,
      adaptiveAnswerTrace next oracle input (rounds input)) = source input

/-- A batch of direct oracle calls, with the answers returned in
the same order. -/
def directBatchFiniteQuery
    {Query Answer : Type} (oracle : Query → Answer) :
    FiniteQuery (fun queries : List Query => queries.map oracle) oracle where
  queries := id
  recover := fun _ answers => answers
  correct := fun _ => rfl

namespace AdaptiveFiniteQuery

variable {Source Middle Last SourceValue MiddleValue LastValue : Type}
variable {source : Source → SourceValue}
variable {middle : Middle → MiddleValue}
variable {last : Last → LastValue}

/-- Recover one batch of middle-oracle answers from the final-oracle
answers for the concatenated inner query lists. -/
def innerBatch
    (inner : FiniteQuery middle last) :
    FiniteQuery (fun queries : List Middle => queries.map middle) last :=
  inner.comp (directBatchFiniteQuery middle)

/-- Reconstruct the outer oracle's answer history from a history of
final-oracle answer batches. The same outer query is reconstructed
from the earlier recovered middle answers at every round. -/
def replayHistory
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last)
    (input : Source) (batches : List (List LastValue)) :
    List (List MiddleValue) :=
  batches.foldl (fun previous answers =>
    match outer.next (input, previous) with
    | none => previous
    | some queries =>
        previous ++ [(innerBatch inner).recover queries answers]) []

/-- Replaying one more answer batch appends the recovered batch if the outer query asks a next
    batch, and otherwise leaves the history unchanged. -/
theorem replayHistory_append_one
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last)
    (input : Source) (batches : List (List LastValue))
    (answers : List LastValue) :
    replayHistory outer inner input (batches ++ [answers]) =
      match outer.next (input, replayHistory outer inner input batches) with
      | none => replayHistory outer inner input batches
      | some queries => replayHistory outer inner input batches ++
          [(innerBatch inner).recover queries answers] := by
  simp only [replayHistory, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- The next final-oracle batch substitutes every inner query list
for the outer batch selected from replayed earlier answers. -/
def composedNext
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last) :
    Source × List (List LastValue) → Option (List Last) :=
  fun input =>
    (outer.next (input.1,
      replayHistory outer inner input.1 input.2)).map
        (fun queries => queries.flatMap inner.queries)

/-- On the actual final-oracle run, replay recovers exactly the
outer strategy's adaptive middle-answer history at every round. -/
theorem replayHistory_actualTrace
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last)
    (input : Source) (rounds : ℕ) :
    replayHistory outer inner input
        (adaptiveAnswerTrace (composedNext outer inner) last input rounds) =
      adaptiveAnswerTrace outer.next middle input rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      have hnext :
          composedNext outer inner
            (input, adaptiveAnswerTrace
              (composedNext outer inner) last input rounds) =
            (outer.next (input,
              adaptiveAnswerTrace outer.next middle input rounds)).map
                (fun queries => queries.flatMap inner.queries) := by
        simp only [composedNext, ih]
      rw [adaptiveAnswerTrace]
      dsimp only
      rw [hnext]
      rw [adaptiveAnswerTrace]
      dsimp only
      cases houter : outer.next
          (input, adaptiveAnswerTrace outer.next middle input rounds) with
      | none =>
          simp only [Option.map_none]
          exact ih
      | some queries =>
          simp only [Option.map_some]
          rw [replayHistory_append_one, ih, houter]
          have hbatch := (innerBatch inner).correct queries
          change (innerBatch inner).recover queries
              ((queries.flatMap inner.queries).map last) =
            queries.map middle at hbatch
          simp only [hbatch]

/-- An adaptive oracle strategy remains semantically correct after
every middle query is replaced by a finite-query reduction. Cost
certificates for the adaptive replay belong to the structured layer. -/
def comp
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last) :
    AdaptiveFiniteQuery source last where
  next := composedNext outer inner
  recover := fun input => outer.recover
    (input.1, replayHistory outer inner input.1 input.2)
  rounds := outer.rounds
  correct := by
    intro input
    have htrace := replayHistory_actualTrace outer inner input
      (outer.rounds input)
    exact (congrArg (fun answers => outer.recover (input, answers))
      htrace).trans (outer.correct input)

end AdaptiveFiniteQuery

/-- A costed adaptive finite-query reduction. Each round's next
batch and the final recovery have standard polynomial-time TM2
programs. The actual query and response transcripts have polynomial
bit length in the source word, and the number of rounds is polynomial.
These fields are the obligations needed for an oracle TM scheduler. -/
structure StructuredAdaptiveFiniteQuery
    {Source Query SourceValue Answer : Type}
    (sourceEncoding : BitEncoding Source)
    (queryEncoding : BitEncoding Query)
    (sourceValueEncoding : BitEncoding SourceValue)
    (answerEncoding : BitEncoding Answer)
    (source : Source → SourceValue)
    (oracle : Query → Answer)
    extends AdaptiveFiniteQuery source oracle where
  roundPolynomial : Polynomial ℕ
  rounds_eq : ∀ input,
    rounds input = roundPolynomial.eval (sourceEncoding.size input)
  nextProgram : Program
    (Source × List (List Answer)) (Option (List Query))
    (prodBitEncoding sourceEncoding
      (listBitEncoding (listBitEncoding answerEncoding)))
    (optionBitEncoding (listBitEncoding queryEncoding))
  nextProgram_run : ∀ input, nextProgram.run input = next input
  recoveryProgram : Program
    (Source × List (List Answer)) SourceValue
    (prodBitEncoding sourceEncoding
      (listBitEncoding (listBitEncoding answerEncoding)))
    sourceValueEncoding
  recoveryProgram_run : ∀ input, recoveryProgram.run input = recover input
  queryBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds < roundPolynomial.eval (sourceEncoding.size input) →
    (optionBitEncoding (listBitEncoding queryEncoding)).size
      (next (input,
        adaptiveAnswerTrace next oracle input rounds)) ≤
      bound.eval (sourceEncoding.size input)
  responseBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds ≤ roundPolynomial.eval (sourceEncoding.size input) →
    (listBitEncoding (listBitEncoding answerEncoding)).size
      (adaptiveAnswerTrace next oracle input rounds) ≤
      bound.eval (sourceEncoding.size input)

end SymPlGH.Reduction.Exact
