module

public import SymPlGH.Reduction.AdaptiveFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Cost obligations for adaptive oracle substitution

Semantic substitution of a finite-query oracle is proved in
`AdaptiveFiniteQuery.comp`. Its adaptive step must replay earlier
answers before issuing the next batch. This certificate records the
standard-TM2 replay and the polynomial transcript bounds; it is an
explicit premise until a generic compiler for that replay is proved.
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

/-- The unproved cost portion of composing an adaptive outer oracle
algorithm with one costed nonadaptive inner reduction. The next and
recovery programs must implement the semantic
composition, and both transcript bounds are for its actual path. -/
structure StructuredAdaptiveCompositionCost
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last) where
  nextProgram : Program
    (Source × List (List LastValue)) (Option (List Last))
    (prodBitEncoding sourceEncoding
      (listBitEncoding (listBitEncoding lastValueEncoding)))
    (optionBitEncoding (listBitEncoding lastEncoding))
  nextProgram_run : ∀ input,
    nextProgram.run input =
      (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next input
  recoveryProgram : Program
    (Source × List (List LastValue)) SourceValue
    (prodBitEncoding sourceEncoding
      (listBitEncoding (listBitEncoding lastValueEncoding)))
    sourceValueEncoding
  recoveryProgram_run : ∀ input,
    recoveryProgram.run input =
      (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).recover input
  queryBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds < outer.roundPolynomial.eval (sourceEncoding.size input) →
    (optionBitEncoding (listBitEncoding lastEncoding)).size
      ((outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
        (input,
          adaptiveAnswerTrace
            (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
            last input rounds)) ≤
      bound.eval (sourceEncoding.size input)
  responseBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds ≤ outer.roundPolynomial.eval (sourceEncoding.size input) →
    (listBitEncoding (listBitEncoding lastValueEncoding)).size
      (adaptiveAnswerTrace
        (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
        last input rounds) ≤
      bound.eval (sourceEncoding.size input)

end SymPlGH.Reduction.Exact
