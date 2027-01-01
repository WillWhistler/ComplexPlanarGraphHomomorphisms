module

public import SymPlGH.Problem.Matching.MatchingSupportedCycleFaceCuts
public import SymPlGH.Problem.Matching.MatchingSupportedOddFaceOrientation
public import SymPlGH.Algorithm.Pfaffian.FaceRegionInteriorVertices

/-!
# Interior vertex parity for supported alternating factors

The matching part of the planar Pfaffian parity proof needs no Euler
formula. A matching-preserving toggle touches a vertex only when the
original selected row is toggled. Hence a face region whose boundary
is one supported alternating factor has an even number of strict
interior vertices.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical symmDiff

noncomputable section

/-- A supported matching flip covers each of its boundary vertices
with an edge of the first contributing matching. -/
theorem supportedFlipRows_boundary_covers_first
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (first second cycleRows : Finset (Fin code.right.length))
    (hfirst : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) first)
    (_hsecond : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) second)
    (hweightFirst : (∏ row ∈ first,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (hweightSecond : (∏ row ∈ second,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (hsubset : cycleRows ⊆ first ∆ second)
    (hflipped : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices)
        (first ∆ cycleRows))
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region = cycleRows)
    (dart : Fin code.right.length × Fin 2)
    (hdart : dart.1 ∈ faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region) :
    ∃ chosen : Fin code.right.length × Fin 2,
      vertexOrbitOfDart (rowGraphSystem degrees weights code hcode) chosen =
        vertexOrbitOfDart (rowGraphSystem degrees weights code hcode) dart ∧
      chosen.1 ∈ first ∧
      chosen.1 ∈ faceRegionBoundaryRows
        (rowGraphSystem degrees weights code hcode) region := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let system := rowGraphSystem degrees weights code hcode
  apply matchingFlip_boundary_covers_base system edges
    (rowVertexToMatchingVertex degrees weights code hcode hvertices)
    first cycleRows hfirst hflipped
  · intro row hrow
    have hpair := supportedDifference_row_endpoints
      degrees weights code hcode hvertices first second
      hweightFirst hweightSecond row (hsubset hrow)
    exact ⟨(rowVertexToMatchingVertex_source
      degrees weights code hcode hvertices row).trans hpair.1.symm,
      (rowVertexToMatchingVertex_target
        degrees weights code hcode hvertices row).trans hpair.2.symm⟩
  · exact hboundary
  · exact hdart

/-- Every face region bounded by a supported matching-preserving
toggle has an even number of strict interior vertex orbits. -/
theorem supportedFlipRows_even_strictInteriorVertices
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (first second cycleRows : Finset (Fin code.right.length))
    (hfirst : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) first)
    (hsecond : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) second)
    (hweightFirst : (∏ row ∈ first,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (hweightSecond : (∏ row ∈ second,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (hsubset : cycleRows ⊆ first ∆ second)
    (hflipped : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices)
        (first ∆ cycleRows))
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region = cycleRows) :
    Even (faceRegionStrictInteriorVertices
      (rowGraphSystem degrees weights code hcode) region).card := by
  let system := rowGraphSystem degrees weights code hcode
  apply even_card_faceRegionStrictInteriorVertices_of_matching
    system (rowGraphSystem_pairing_flag degrees weights code hcode)
    region first
  · exact supportedPerfectSelection_rowVertexOneHotFlags
      degrees weights code hcode hvertices first hfirst hweightFirst
  · intro dart hdart
    exact supportedFlipRows_boundary_covers_first
      degrees weights code hcode hvertices first second cycleRows
      hfirst hsecond hweightFirst hweightSecond hsubset hflipped
      region hboundary dart hdart

/-- The strict interior vertex count is even for any face region
whose boundary is one supported alternating factor. -/
theorem supportedAlternatingFactor_even_strictInteriorVertices
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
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
        first second hfirst hsecond).cycleFactorsFinset)
    (region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)))
    (hboundary : faceRegionBoundaryRows
      (rowGraphSystem degrees weights code hcode) region =
        alternatingFactorEdges
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle) :
    Even (faceRegionStrictInteriorVertices
      (rowGraphSystem degrees weights code hcode) region).card := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let cycleRows := alternatingFactorEdges edges first second hfirst hsecond cycle
  have hsubset : cycleRows ⊆ first ∆ second :=
    alternatingFactorEdges_subset_symmDiff
      edges first second hfirst hsecond cycle
  have hflipped : IsPerfectSelection edges (first ∆ cycleRows) :=
    alternatingFactor_flip_perfect
      edges first second hfirst hsecond cycle hcycle
  exact supportedFlipRows_even_strictInteriorVertices
    degrees weights code hcode hvertices first second cycleRows
    hfirst hsecond hweightFirst hweightSecond hsubset hflipped
    region hboundary

end
end SymPlGH.Problem.Matching
