module

public import SymPlGH.Reduction.StructuredAdaptiveGuardedComposition

/-!
# Derived bounds for guarded adaptive substitution

The genuine replay state is bounded by the outer answer transcript.
The final query batch is bounded by the outer query batch and the
inner structured query writer. Neither assertion needs a separate
cost premise.
-/

@[expose] public section

namespace SymPlGH.Complexity

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Polynomial output-size control lifts through the framed-list
encoding. The number of entries and every entry payload fit inside
the original list word. -/
theorem PolynomialOutputSize.listMap
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {function : Input → Output}
    (hsize : PolynomialOutputSize
      inputEncoding outputEncoding function) :
    PolynomialOutputSize
      (listBitEncoding inputEncoding)
      (listBitEncoding outputEncoding)
      (List.map function) := by
  obtain ⟨constant, exponent, hbound⟩ := hsize
  let polynomial : Polynomial ℕ :=
    2 * (Polynomial.X *
      (monomialMajorant constant exponent + 1) + 1)
  apply PolynomialOutputSize.of_polynomial_bound polynomial
  intro entries
  let wordSize := (listBitEncoding inputEncoding).size entries
  have hsingle : ∀ output ∈ entries.map function,
      outputEncoding.size output ≤
        constant * (wordSize + 1) ^ exponent := by
    intro output houtput
    obtain ⟨input, hmem, rfl⟩ := List.mem_map.mp houtput
    exact (hbound input).trans
      (Nat.mul_le_mul_left constant
        (Nat.pow_le_pow_left
          (Nat.add_le_add_right
            (elementSize_le_listBitEncodingSize inputEncoding hmem) 1)
          exponent))
  have hresult := listBitEncoding_size_le outputEncoding
    (entries.map function)
    (constant * (wordSize + 1) ^ exponent) hsingle
  have hlength : (entries.map function).length ≤ wordSize := by
    simpa only [List.length_map, wordSize] using
      length_le_listBitEncodingSize inputEncoding entries
  have hproduct := Nat.mul_le_mul_right
    (constant * (wordSize + 1) ^ exponent + 1) hlength
  change (listBitEncoding outputEncoding).size (entries.map function) ≤
    polynomial.eval wordSize
  simp only [polynomial, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one,
    monomialMajorant_eval]
  omega

/-- Appending a row to a list of rows adds twice the row size plus 2 to the encoded size. -/
theorem nestedListBitEncoding_size_append_one
    {Entry : Type} (encoding : BitEncoding Entry)
    (rows : List (List Entry)) (row : List Entry) :
    (listBitEncoding (listBitEncoding encoding)).size (rows ++ [row]) =
      (listBitEncoding (listBitEncoding encoding)).size rows +
        2 * (listBitEncoding encoding).size row + 2 := by
  have happend := listBitEncoding_size_append
    (listBitEncoding encoding) rows [row]
  have hsingle :
      (listBitEncoding (listBitEncoding encoding)).size [row] =
        2 * (listBitEncoding encoding).size row + 4 := by
    simp only [listBitEncoding_size, listEncodingTokenCount]
    omega
  rw [hsingle] at happend
  omega

end SymPlGH.Complexity

namespace SymPlGH.Reduction.Exact

open SymPlGH
open SymPlGH.Complexity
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

theorem replayFold_prefix
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last)
    (input : Source)
    (batches : List (List LastValue))
    (history : List (List MiddleValue)) :
    ∃ suffix,
      batches.foldl (fun previous answers =>
        match outer.next (input, previous) with
        | none => previous
        | some queries =>
            previous ++ [(AdaptiveFiniteQuery.innerBatch inner).recover
              queries answers]) history = history ++ suffix := by
  induction batches generalizing history with
  | nil => exact ⟨[], by simp⟩
  | cons answers batches ih =>
      cases hnext : outer.next (input, history) with
      | none =>
          simpa [hnext] using ih history
      | some queries =>
          obtain ⟨suffix, hsuffix⟩ := ih
            (history ++ [(AdaptiveFiniteQuery.innerBatch inner).recover
              queries answers])
          refine ⟨[(AdaptiveFiniteQuery.innerBatch inner).recover
            queries answers] ++ suffix, ?_⟩
          simpa [hnext, List.append_assoc] using hsuffix

/-- The replay history of an extended answer list extends the history of the prefix. -/
theorem replayHistory_prefix
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last)
    (input : Source)
    (consumed remaining : List (List LastValue)) :
    ∃ suffix,
      outer.replayHistory inner input (consumed ++ remaining) =
        outer.replayHistory inner input consumed ++ suffix := by
  rw [AdaptiveFiniteQuery.replayHistory,
    List.foldl_append]
  exact replayFold_prefix outer inner input remaining _

/-- The encoded replay history of a prefix of the batches is no larger than that of the full list. -/
theorem replayHistory_prefix_size_le
    (outer : AdaptiveFiniteQuery source middle)
    (inner : FiniteQuery middle last)
    (input : Source)
    (consumed remaining : List (List LastValue)) :
    (listBitEncoding (listBitEncoding middleValueEncoding)).size
      (outer.replayHistory inner input consumed) ≤
    (listBitEncoding (listBitEncoding middleValueEncoding)).size
      (outer.replayHistory inner input (consumed ++ remaining)) := by
  obtain ⟨suffix, hsuffix⟩ :=
    replayHistory_prefix outer inner input consumed remaining
  rw [hsuffix]
  have h := listBitEncoding_size_append
    (listBitEncoding middleValueEncoding)
    (outer.replayHistory inner input consumed) suffix
  have hnonneg :
      2 ≤ (listBitEncoding (listBitEncoding middleValueEncoding)).size
        suffix := by
    cases suffix with
    | nil => simp [listBitEncoding_size, listEncodingTokenCount]
    | cons head tail =>
        simp only [listBitEncoding_size, listEncodingTokenCount]
        omega
  omega

/-- The outer response-transcript bound pays for every genuine replay
prefix. The product frame contributes only twice the source size and
one separator bit. -/
theorem guarded_replay_cap_exists
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last) :
    ∃ capPolynomial : Polynomial ℕ,
      ∀ input rounds,
        rounds ≤ outer.roundPolynomial.eval (sourceEncoding.size input) →
        ∀ consumed remaining,
          adaptiveAnswerTrace
            (AdaptiveFiniteQuery.composedNext outer.toAdaptiveFiniteQuery
              inner.toFiniteQuery) last input rounds =
            consumed ++ remaining →
          (prodBitEncoding sourceEncoding
            (listBitEncoding (listBitEncoding middleValueEncoding))).size
              (input, outer.toAdaptiveFiniteQuery.replayHistory
                inner.toFiniteQuery input consumed) ≤
            capPolynomial.eval (sourceEncoding.size input) := by
  obtain ⟨answerBound, hanswer⟩ := outer.responseBitBound
  refine ⟨2 * Polynomial.X + 1 + answerBound, ?_⟩
  intro input rounds hround consumed remaining hsplit
  have hprefix := replayHistory_prefix_size_le
    (middleValueEncoding := middleValueEncoding)
    outer.toAdaptiveFiniteQuery inner.toFiniteQuery
    input consumed remaining
  rw [← hsplit] at hprefix
  have hfull := AdaptiveFiniteQuery.replayHistory_actualTrace
    outer.toAdaptiveFiniteQuery inner.toFiniteQuery input rounds
  rw [hfull] at hprefix
  have hbound := hanswer input rounds hround
  simp only [prodBitEncoding_size, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one,
    Polynomial.eval_X] at ⊢
  omega

/-- The inner query printer carries enough size evidence to bound the
substituted query batch from the outer batch bound. -/
theorem guarded_substituted_query_bound_exists
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds < outer.roundPolynomial.eval (sourceEncoding.size input) →
      (optionBitEncoding (listBitEncoding lastEncoding)).size
        ((outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          (input,
            adaptiveAnswerTrace
              (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
              last input rounds)) ≤
        bound.eval (sourceEncoding.size input) := by
  let batchWriter := mapOptionProgram
    (inner.innerBatchStructured).queryProgram []
  obtain ⟨writerBound, hwriter⟩ :=
    batchWriter.outputSize.exists_polynomial_majorant
  obtain ⟨outerBound, houter⟩ := outer.queryBitBound
  refine ⟨writerBound.comp outerBound, ?_⟩
  intro input rounds hround
  let middleBatch := outer.next
    (input, adaptiveAnswerTrace outer.next middle input rounds)
  have hwriterRun : batchWriter.run middleBatch =
      middleBatch.map (fun queries => queries.flatMap inner.queries) := by
    rw [mapOptionProgram_run]
    cases middleBatch with
    | none => rfl
    | some queries =>
        simp only [Option.map_some]
        exact congrArg some
          ((inner.innerBatchStructured).queryProgram_run queries)
  have htrace := AdaptiveFiniteQuery.replayHistory_actualTrace
    outer.toAdaptiveFiniteQuery inner.toFiniteQuery input rounds
  have hquery :
      (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
        (input, adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input rounds) = batchWriter.run middleBatch := by
    change (outer.next (input,
      outer.toAdaptiveFiniteQuery.replayHistory inner.toFiniteQuery input
        (adaptiveAnswerTrace
          (AdaptiveFiniteQuery.composedNext outer.toAdaptiveFiniteQuery
            inner.toFiniteQuery) last input rounds))).map
      (fun queries => queries.flatMap inner.queries) = _
    rw [htrace, hwriterRun]
  rw [hquery, Polynomial.eval_comp]
  exact (hwriter middleBatch).trans
    ((polynomial_eval_mono writerBound) (houter input rounds hround))

/-- An oracle with polynomial answer length gives a polynomial bound
for the entire genuine adaptive answer transcript. -/
theorem guarded_substituted_response_bound_exists
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (horacle : PolynomialOutputSize
      lastEncoding lastValueEncoding last) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds ≤ outer.roundPolynomial.eval (sourceEncoding.size input) →
      (listBitEncoding (listBitEncoding lastValueEncoding)).size
        (adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input rounds) ≤
        bound.eval (sourceEncoding.size input) := by
  let next := (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
  obtain ⟨queryBound, hquery⟩ :=
    guarded_substituted_query_bound_exists outer inner
  obtain ⟨answerBound, hanswer⟩ :=
    horacle.listMap.exists_polynomial_majorant
  let batchBound := answerBound.comp queryBound
  refine ⟨2 + outer.roundPolynomial * (2 * batchBound + 2), ?_⟩
  intro input rounds hround
  have hstrong : ∀ count,
      count ≤ outer.roundPolynomial.eval (sourceEncoding.size input) →
      (listBitEncoding (listBitEncoding lastValueEncoding)).size
        (adaptiveAnswerTrace next last input count) ≤
        2 + count *
          (2 * batchBound.eval (sourceEncoding.size input) + 2) := by
    intro count hcount
    induction count with
    | zero =>
        simp [adaptiveAnswerTrace, listBitEncoding_size,
          listEncodingTokenCount]
    | succ prior ih =>
        have hprior : prior <
            outer.roundPolynomial.eval (sourceEncoding.size input) := by
          omega
        have hpriorLe : prior ≤
            outer.roundPolynomial.eval (sourceEncoding.size input) := by
          omega
        have hbefore := ih hpriorLe
        cases hnext : next
            (input, adaptiveAnswerTrace next last input prior) with
        | none =>
            simp only [adaptiveAnswerTrace, hnext]
            have hmul :
                (prior + 1) *
                    (2 * batchBound.eval (sourceEncoding.size input) + 2) =
                  prior *
                    (2 * batchBound.eval (sourceEncoding.size input) + 2) +
                    (2 * batchBound.eval (sourceEncoding.size input) + 2) := by
              ring
            rw [hmul]
            omega
        | some queries =>
            have hqueries := hquery input prior hprior
            change (optionBitEncoding
              (listBitEncoding lastEncoding)).size
                (next (input, adaptiveAnswerTrace next last input prior)) ≤
              queryBound.eval (sourceEncoding.size input)
              at hqueries
            rw [hnext, optionBitEncoding_size_some] at hqueries
            have hbatch := hanswer queries
            have hbatchLe :
                (listBitEncoding lastValueEncoding).size
                  (queries.map last) ≤
                batchBound.eval (sourceEncoding.size input) := by
              calc
                _ ≤ answerBound.eval
                    ((listBitEncoding lastEncoding).size queries) := hbatch
                _ ≤ answerBound.eval
                    (queryBound.eval (sourceEncoding.size input)) :=
                  (polynomial_eval_mono answerBound) (by omega)
                _ = _ := by simp only [batchBound, Polynomial.eval_comp]
            have happend := nestedListBitEncoding_size_append_one
              lastValueEncoding
              (adaptiveAnswerTrace next last input prior)
              (queries.map last)
            simp only [adaptiveAnswerTrace, hnext]
            rw [happend]
            have hmul :
                (prior + 1) *
                    (2 * batchBound.eval (sourceEncoding.size input) + 2) =
                  prior *
                    (2 * batchBound.eval (sourceEncoding.size input) + 2) +
                    (2 * batchBound.eval (sourceEncoding.size input) + 2) := by
              ring
            rw [hmul]
            omega
  have hsize := hstrong rounds hround
  have hmult := Nat.mul_le_mul_right
    (2 * batchBound.eval (sourceEncoding.size input) + 2) hround
  have hfinal :
      (listBitEncoding (listBitEncoding lastValueEncoding)).size
        (adaptiveAnswerTrace next last input rounds) ≤
        2 + outer.roundPolynomial.eval (sourceEncoding.size input) *
          (2 * batchBound.eval (sourceEncoding.size input) + 2) := by
    omega
  simpa only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one, batchBound, next] using hfinal

/-- A fixed polynomial answer-size bound is the only additional
resource needed for costed adaptive substitution. -/
noncomputable def guardedAdaptiveCompositionBoundsOfOracleOutputSize
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (resetSource : Source)
    (horacle : PolynomialOutputSize
      lastEncoding lastValueEncoding last) :
    GuardedAdaptiveCompositionBounds outer inner := by
  let capPolynomial := Classical.choose
    (guarded_replay_cap_exists outer inner)
  have hcap := Classical.choose_spec
    (guarded_replay_cap_exists outer inner)
  exact {
    capPolynomial := capPolynomial
    resetSource := resetSource
    capSafe := hcap
    queryBitBound := guarded_substituted_query_bound_exists outer inner
    responseBitBound :=
      guarded_substituted_response_bound_exists outer inner horacle
  }

/-- The guarded standard-TM2 substitution compiler, requiring only
polynomial growth of individual final-oracle answers. -/
noncomputable def StructuredAdaptiveFiniteQuery.compOfOracleOutputSize
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last)
    (resetSource : Source)
    (horacle : PolynomialOutputSize
      lastEncoding lastValueEncoding last) :
    StructuredAdaptiveFiniteQuery
      sourceEncoding lastEncoding sourceValueEncoding
      lastValueEncoding source last :=
  (guardedAdaptiveCompositionBoundsOfOracleOutputSize
    outer inner resetSource horacle).compile outer inner

end SymPlGH.Reduction.Exact
