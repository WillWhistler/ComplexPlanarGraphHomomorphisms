module

public import SymPlGH.Problem.TwoSorted.TwoSortedTypedPublicFiniteQuery
public import SymPlGH.Problem.Source.SourceFieldBatch
public import SymPlGH.Problem.Source.SourceCostedTypedContextualAvailability
public import PlanarHom.TypedSourceSideCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Generated-field typed block queries to public planar GH

The typed source and the public symmetric block have the same exact
matrix after a supplied field embedding. Domain indicators commute
with that embedding. The fixed-field retraction reads only answers
known to lie in the embedded source field.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open SymPlGH.Reduction.Exact

noncomputable section

/-- The copied real-language side map and the official symmetric-block
side map agree on every colour, including empty shores. -/
theorem ambientSide_eq_colourSide {x y : ℕ} :
    PlanarHom.TypedSideSourceAccess.ambientSide x y =
      (colourSide : Fin (x + y) → Bool) := by
  funext colour
  refine Fin.addCases (fun i => ?_) (fun j => ?_) colour
  · simp
  · simp

/-- Their fixed-domain indicators therefore describe the same two
colour subsets of the combined domain. -/
theorem typedDomains_eq_publicDomains {x y : ℕ} :
    domains x y =
      PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide : Fin (x + y) → Bool) := by
  rw [PlanarHom.TypedSideSourceAccess.domains_eq_bipartite,
    ambientSide_eq_colourSide]

end
end SymPlGH.TwoSorted
