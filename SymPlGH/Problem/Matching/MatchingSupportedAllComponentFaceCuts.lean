module

public import SymPlGH.Problem.Matching.MatchingAllComponentFaceCuts
public import SymPlGH.Problem.Matching.MatchingSupportedCycleFaceCuts

/-!
# Supported alternating cuts in arbitrary planar inputs

A supported alternating factor is a matching-preserving toggle and
therefore has even incidence in the actual row/flag graph. The
componentwise planar cycle-cut theorem supplies its labelled
face-region boundary without a graph-connectedness hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical symmDiff

noncomputable section

/-- Every supported alternating factor of a planar matching input
is the boundary-row set of a face region, even when the input has
several components. -/
theorem supportedAlternatingFactor_exists_faceRegion_boundaryRows_allComponents
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hplanar : code.IsPlane)
    (first second : Finset (Fin code.right.length))
    (hfirst : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) first)
    (hsecond : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) second)
    (hweightFirst : (∏ row ∈ first,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (hweightSecond : (∏ row ∈ second,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond).cycleFactorsFinset) :
    ∃ region : Finset
        (FaceOrbit (rowGraphSystem degrees weights code hcode)),
      faceRegionBoundaryRows
        (rowGraphSystem degrees weights code hcode) region =
          alternatingFactorEdges
            (allMatchingGraphEdges degrees weights code hcode hvertices)
            first second hfirst hsecond cycle := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let cycleRows := alternatingFactorEdges edges first second hfirst hsecond cycle
  have hsubset : cycleRows ⊆ first ∆ second :=
    alternatingFactorEdges_subset_symmDiff
      edges first second hfirst hsecond cycle
  have hflipped : IsPerfectSelection edges (first ∆ cycleRows) :=
    alternatingFactor_flip_perfect
      edges first second hfirst hsecond cycle hcycle
  apply matching_exists_faceRegion_with_boundaryRows_allComponents
    degrees weights code hcode hplanar cycleRows
  exact supportedFlipRows_rowVertexParity_zero
    degrees weights code hcode hvertices first second cycleRows
    hfirst hsecond hweightFirst hweightSecond hsubset hflipped

end
end SymPlGH.Problem.Matching
