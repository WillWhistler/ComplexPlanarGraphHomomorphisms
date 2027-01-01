module

public import SymPlGH.Reduction.StructuredFiniteQueryOneRound
public import SymPlGH.Problem.AdaptivePublicReduction

/-!
# Source-generated finite batches at the public GH hardness endpoint

Each finite-query reduction constructs every planar query from the source
word before seeing an answer. The one-round scheduler and the public
GH serializer yield a charged adaptive challenge reduction. No promise about
off-trace oracle-machine histories is needed for this construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- A physical finite query to the fixed GH oracle is a one-round
adaptive reduction in the challenge's literal input and output words. -/
def StructuredFiniteQuery.toGHOneRoundAdaptive
    (reduction : StructuredFiniteQuery
      SymPlGH.bitstringEncoding publicInputBits.toFinEncoding
      SymPlGH.natBitEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      source (value P)) :
    AdaptiveOracleReduction encodePlaneGraphInput
      (encodeValue P.field) (value P) source :=
  StructuredAdaptiveFiniteQuery.toGHAdaptiveOracleReduction P
    (reduction.toOneRoundAdaptive
      (ghFieldValue_polynomialOutputSize P))

/-- Source-generated, costed planar GH query batches for every counting
problem certify the public adaptive Turing-hardness branch. -/
theorem isTuringHard_of_structuredGHFinite
    (reductions : ∀ problem : CountingProblem,
      Nonempty (StructuredFiniteQuery
        SymPlGH.bitstringEncoding publicInputBits.toFinEncoding
        SymPlGH.natBitEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
        problem.count (value P))) :
    IsTuringHard P := by
  intro problem
  obtain ⟨reduction⟩ := reductions problem
  exact Or.inr ⟨StructuredFiniteQuery.toGHOneRoundAdaptive P reduction⟩

end SymPlGH.GHStatement
