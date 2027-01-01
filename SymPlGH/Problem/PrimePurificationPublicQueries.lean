module

public import SymPlGH.Problem.PrimePurification
public import SymPlGH.Problem.ParallelInterpolationFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# Exact public queries for the prime specialization

Both directions use the literal matrix supports and the corresponding
product-compatibility maps. The number field and graph encoding stay fixed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH.Problem

/-- Replace the free generators by distinct primes with reciprocal
costed public finite queries. -/
def primePurificationPublicQueries {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    PublicFiniteQuery P (primePurifiedExactPresentation P pure) ×
      PublicFiniteQuery (primePurifiedExactPresentation P pure) P := by
  let Q := primePurifiedExactPresentation P pure
  constructor
  · change PublicFiniteQuery ({Q with interaction := P.interaction} : Presentation q) Q
    exact publicBinaryInterpolationFiniteQuery Q P.interaction
      (fun i j => (primePurifiedExact_zero_iff P pure hpure i j).mpr)
      (primePurifiedExact_hasProductMaps_reverse P pure hpure)
  · change PublicFiniteQuery ({P with interaction := Q.interaction} : Presentation q) P
    exact publicBinaryInterpolationFiniteQuery P Q.interaction
      (fun i j => (primePurifiedExact_zero_iff P pure hpure i j).mp)
      (primePurifiedExact_hasProductMaps P pure hpure)

end SymPlGH.GHStatement
