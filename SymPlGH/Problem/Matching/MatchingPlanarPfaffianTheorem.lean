module

public import SymPlGH.Problem.Matching.MatchingSupportedBoundaryOrbit
public import SymPlGH.Problem.Matching.MatchingSupportedRegionInteriorParity
public import SymPlGH.Problem.Matching.MatchingSupportedOddFaceOrientation
public import SymPlGH.Problem.Matching.MatchingLoopPartition
public import SymPlGH.Algorithm.Pfaffian.MatchingSupportedReorientedPfaffian
public import SymPlGH.Algorithm.Pfaffian.MatchingCycleFaceRegionCriterion
/-!
# Algebraic planar Pfaffian identity for matching Holant

The partial-map orbit calculation closes the Kasteleyn face-region
criterion on every finite planar matching input, including parallel
rows and disconnected components. This module proves the exact
signed Pfaffian identity. It does not assert a polynomial bit-cost
evaluator for the orientation or Pfaffian.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- Every planar matching input has the supported alternating
face-region certificates needed for the exact Pfaffian sign proof. -/
theorem hasSupportedAlternatingFaceRegions_of_planar
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hplanar : code.IsPlane) :
    HasSupportedAlternatingFaceRegions
      (rowGraphSystem degrees weights code hcode)
      (allMatchingGraphEdges degrees weights code hcode hvertices) := by
  intro first second hfirst hsecond hweightFirst hweightSecond
    cycle hcycle state hstate k hcard _hstart
  obtain ⟨region, hbounds, hoddEuler⟩ :=
    supportedFactor_exists_boundsFaceRegion_oddEuler
      degrees weights code hcode hvertices
      first second hfirst hsecond hweightFirst hweightSecond
      cycle hcycle state hstate hcard hplanar
  have hboundary :
      faceRegionBoundaryRows
        (rowGraphSystem degrees weights code hcode) region =
          alternatingFactorEdges
            (allMatchingGraphEdges degrees weights code hcode hvertices)
            first second hfirst hsecond cycle := hbounds.1
  have heven := supportedAlternatingFactor_even_strictInteriorVertices
    degrees weights code hcode hvertices
    first second hfirst hsecond hweightFirst hweightSecond
    cycle hcycle region hboundary
  have hregion := odd_faceRegionCard_add_internalRows_of_oddEuler
    (rowGraphSystem degrees weights code hcode) region
    hoddEuler heven
  exact ⟨region, hbounds, hregion⟩

end
end SymPlGH.Problem.Matching
