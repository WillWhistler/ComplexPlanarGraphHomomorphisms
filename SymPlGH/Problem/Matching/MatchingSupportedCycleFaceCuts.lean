module

public import SymPlGH.Problem.Matching.MatchingOddFaceOrientation
public import SymPlGH.Algorithm.Pfaffian.FaceCutRegion
public import SymPlGH.Algorithm.Pfaffian.PerfectSelectionCycleParity
public import SymPlGH.Problem.Matching.MatchingVertexOrbit
public import SymPlGH.Problem.Matching.MatchingSupportedAlternatingCycles
public import SymPlGH.Algorithm.Pfaffian.MatchingPerfectFlip
public import SymPlGH.Algorithm.Pfaffian.MatchingFlipLocalFaceSide

/-!
# Supported alternating cycles are face-cut boundaries

For a contributing pair of perfect selections, every edge in their
difference has its original endpoint pair in the row/flag rotation
system. An alternating factor can be flipped while preserving a
perfect selection, so its rows have even incidence. Cycle-cut duality
then supplies a face region with exactly those boundary rows in a
connected planar input.

This theorem identifies the labelled boundary set. The ordered
traversal side and the disk parity needed by the Pfaffian sign
criterion remain separate geometric obligations.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical symmDiff

noncomputable section

/-- The active vertex orbit embeds in the numbered Pfaffian vertex
set. Its image omits isolated left rows, which cannot be endpoints of
a supported matching edge. -/
def rowVertexToMatchingVertex
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) :
    OrbitQuotient (rowGraphSystem degrees weights code hcode).left ↪
      Fin (2 * m) where
  toFun := fun vertex =>
    finCongr hvertices
      ((rowVertexOrbitEquiv degrees weights code hcode vertex).val)
  inj' := by
    intro first second heq
    apply (rowVertexOrbitEquiv degrees weights code hcode).injective
    apply Subtype.ext
    exact (finCongr hvertices).injective heq

/-- Either flag's vertex orbit maps to its actual left-row endpoint. -/
theorem rowVertexToMatchingVertex_flag
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (row : Fin code.right.length) (flag : Fin 2) :
    rowVertexToMatchingVertex degrees weights code hcode hvertices
        (vertexOrbitOfDart
          (rowGraphSystem degrees weights code hcode) (row, flag)) =
      finCongr hvertices
        (endpointVertex degrees weights code hcode row flag) := by
  exact congrArg (finCongr hvertices)
    (rowVertexOrbitEquiv_flag_val degrees weights code hcode row flag)

/-- The row/flag source orbit maps to the original flag-zero left
vertex number. -/
theorem rowVertexToMatchingVertex_source
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (row : Fin code.right.length) :
    rowVertexToMatchingVertex degrees weights code hcode hvertices
        (rowVertexSource (rowGraphSystem degrees weights code hcode) row) =
      finCongr hvertices (endpointVertex degrees weights code hcode row 0) := by
  exact congrArg (finCongr hvertices)
    (rowVertexOrbitEquiv_flag_val degrees weights code hcode row 0)

/-- The row/flag target orbit maps to the original flag-one left
vertex number. -/
theorem rowVertexToMatchingVertex_target
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (row : Fin code.right.length) :
    rowVertexToMatchingVertex degrees weights code hcode hvertices
        (rowVertexTarget (rowGraphSystem degrees weights code hcode) row) =
      finCongr hvertices (endpointVertex degrees weights code hcode row 1) := by
  exact congrArg (finCongr hvertices)
    (rowVertexOrbitEquiv_flag_val degrees weights code hcode row 1)

/-- A supported perfect-matching flip has even incidence in the
actual input's row/flag vertex-orbit graph. -/
theorem supportedFlipRows_rowVertexParity_zero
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
        (first ∆ cycleRows)) :
    edgeParityMap
      (rowVertexSource (rowGraphSystem degrees weights code hcode))
      (rowVertexTarget (rowGraphSystem degrees weights code hcode))
        (rowSetBits cycleRows) = 0 := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let system := rowGraphSystem degrees weights code hcode
  apply edgeParityMap_rowSetBits_eq_zero_of_vertexEmbedding
    (rowVertexToMatchingVertex degrees weights code hcode hvertices)
    (fun row => (edges row).source) (fun row => (edges row).target)
    (rowVertexSource system) (rowVertexTarget system)
    cycleRows
  · intro row hrow
    have hpair := supportedDifference_row_endpoints
      degrees weights code hcode hvertices first second
      hweightFirst hweightSecond row (hsubset hrow)
    exact (rowVertexToMatchingVertex_source
      degrees weights code hcode hvertices row).trans hpair.1.symm
  · intro row hrow
    have hpair := supportedDifference_row_endpoints
      degrees weights code hcode hvertices first second
      hweightFirst hweightSecond row (hsubset hrow)
    exact (rowVertexToMatchingVertex_target
      degrees weights code hcode hvertices row).trans hpair.2.symm
  · exact matchingFlip_primalParity_zero edges first cycleRows
      hfirst hflipped

/-- Along two consecutive supported boundary rows, the region side
seen at the departure flag is unchanged. -/
theorem supportedFlipRows_boundaryStep_sameSide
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
    (incoming outgoing : Fin code.right.length × Fin 2)
    (hcommon : vertexOrbitOfDart
      (rowGraphSystem degrees weights code hcode)
        ((rowGraphSystem degrees weights code hcode).right incoming) =
      vertexOrbitOfDart
        (rowGraphSystem degrees weights code hcode) outgoing)
    (hincoming : incoming.1 ∈ cycleRows)
    (houtgoing : outgoing.1 ∈ cycleRows)
    (hdistinctRows : incoming.1 ≠ outgoing.1) :
    faceSource (rowGraphSystem degrees weights code hcode) incoming ∈
        region ↔
      faceSource (rowGraphSystem degrees weights code hcode) outgoing ∈
        region := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let system := rowGraphSystem degrees weights code hcode
  apply matchingFlip_boundaryStep_sameSide system
    (rowGraphSystem_pairing_flag degrees weights code hcode)
    edges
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
  · exact hcommon
  · exact hincoming
  · exact houtgoing
  · exact hdistinctRows

end
end SymPlGH.Problem.Matching
