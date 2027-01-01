module

public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch
public import SymPlGH.Problem.TypedPendantFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Joint typed cap and Gram tests

The first rectangular label supplies the two cap vectors and its
row Gram. A second label supplies one more row cap. These resources
coexist in one language. The compiler realizes their private
vertices with the declared colour domains.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

open scoped Matrix

variable {Q W K : Type} [Field K] [Algebra ℚ K]
variable {q dimension bt ut dt : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

/-- The column-sum unary obtained by exposing the second terminal. -/
def columnTable
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (D : Fin dt → Set (Fin q))
    (selected : Fin bt) (rowTag : Fin dt) (colour : Fin q) : K :=
  ∑ x, M selected x colour * indicator (D rowTag) x

end SymPlGH.TypedPendant
