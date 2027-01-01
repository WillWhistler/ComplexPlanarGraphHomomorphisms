module

public import SymPlGH.Problem.AdaptivePublicCost

/-!
# Structured adaptive GH reductions at the public challenge endpoint

The physical next-round and recovery machines, transcript bounds and
semantic trace equation assemble an exact adaptive oracle reduction for the
public planar GH challenge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- A fixed-field structured adaptive reduction is a public planar GH
adaptive reduction under the challenge's encodings. -/
def StructuredAdaptiveFiniteQuery.toGHAdaptiveOracleReduction
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits.toFinEncoding
      natBitEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      source (value P)) :
    AdaptiveOracleReduction encodePlaneGraphInput
      (encodeValue P.field) (value P) source where
  next := reduction.next
  recover := reduction.recover
  roundPolynomial := reduction.roundPolynomial
  nextPolynomialTime :=
    StructuredAdaptiveFiniteQuery.publicGHNext_polytime P.field reduction
  recoveryPolynomialTime :=
    StructuredAdaptiveFiniteQuery.publicGHRecovery_polytime P.field reduction
  queryLengthBound :=
    StructuredAdaptiveFiniteQuery.public_gh_query_length_bound P.field reduction
  responseLengthBound :=
    StructuredAdaptiveFiniteQuery.public_gh_response_length_bound P.field reduction
  correct := StructuredAdaptiveFiniteQuery.public_gh_correct P.field reduction

/-- Structured adaptive reductions from each counting problem certify the
public GH Turing-hardness branch. -/
theorem isTuringHard_of_structuredGHAdaptive
    (reductions : ∀ problem : CountingProblem,
      Nonempty (StructuredAdaptiveFiniteQuery
        bitstringEncoding publicInputBits.toFinEncoding
        natBitEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
        problem.count (value P))) :
    IsTuringHard P := by
  intro problem
  obtain ⟨reduction⟩ := reductions problem
  exact Or.inr ⟨StructuredAdaptiveFiniteQuery.toGHAdaptiveOracleReduction
    P reduction⟩

end SymPlGH.GHStatement
