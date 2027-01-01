module

public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveQuerySerializer
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveRecoveryProgram

/-!
# Costed adaptive finite queries imply canonical Turing hardness

A structured adaptive reduction to the official planar exact oracle carries
the same next-batch and recovery functions as the challenge statement. The
physical public-word adapters prove both standard-TM2 time fields. The
structured bounds transfer to the statement's actual option and answer
words without changing the round polynomial.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

variable {d : ℕ} (P : Presentation d)
variable {source : List Bool → ℕ}
variable {oracle : PlaneInput P → P.K}

/-- A structured reduction on framed Boolean words and official planar
queries is a canonical adaptive oracle reduction on public words. -/
def StructuredAdaptiveFiniteQuery.toAdaptiveOracleReduction
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source oracle) :
    AdaptiveOracleReduction P oracle source where
  next := reduction.next
  recover := reduction.recover
  roundPolynomial := reduction.roundPolynomial
  nextPolynomialTime := StructuredAdaptiveFiniteQuery.publicNext_polytime P reduction
  recoveryPolynomialTime :=
    StructuredAdaptiveFiniteQuery.publicRecovery_polytime P reduction
  queryLengthBound :=
    StructuredAdaptiveFiniteQuery.publicQueryLengthBound P reduction
  responseLengthBound :=
    StructuredAdaptiveFiniteQuery.public_response_length_bound P reduction
  correct := StructuredAdaptiveFiniteQuery.publicCorrect P reduction

/-- A structured adaptive reduction from every counting problem is a
certificate of the statement's adaptive exact-oracle hardness branch. -/
theorem isTuringHard_of_structuredAdaptiveFiniteQuery
    (reductions : ∀ problem : CountingProblem,
      Nonempty (StructuredAdaptiveFiniteQuery
        bitstringEncoding (planeInputBitEncoding P)
        natBitEncoding (valueBitEncoding P)
        problem.count (planarHolantTarget P))) :
    IsTuringHard P := by
  intro problem
  obtain ⟨reduction⟩ := reductions problem
  exact Or.inr ⟨StructuredAdaptiveFiniteQuery.toAdaptiveOracleReduction P reduction⟩

end SymPlGH.Bridge
