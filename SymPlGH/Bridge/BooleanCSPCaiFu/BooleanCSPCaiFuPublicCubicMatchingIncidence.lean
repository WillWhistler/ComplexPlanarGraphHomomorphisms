module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPublicCubicMatchingEndpoints
public import PlanarHom.FisherIncidenceAlgebra

/-!
# The public cubic multigraph and the paid matching incidence code

The incidence equivalence below uses the original edge occurrences, including
parallel edges, and the original declared vertices, including the empty graph.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open PlanarHom.Complexity
open SymPlGH.GHStatement
open scoped Classical

/-- The unsigned graph read directly from the physical matching code. -/
noncomputable def caiFuXZZMatchingIncidenceGraph
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    PlanarHom.MultiGraph
      (Fin (caiFuXZZMatchingRawCode input).left.length)
      (Fin (caiFuXZZMatchingRawCode input).right.length) :=
  ⟨fun row => endpointVertex [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) row 0,
   fun row => endpointVertex [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) row 1⟩

/-- The edges of the public cubic multigraph are the edges of the matching code. -/
noncomputable def caiFuXZZMatchingEdgeIndex
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    Fin input.val.val.toPlanarHomMixedCode.edges.length ≃
      Fin (caiFuXZZMatchingRawCode input).right.length :=
  finCongr (by
    simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]
      using (caiFuXZZMatchingRawCode_rightLength input).symm)

/-- An edge of the matching code has the index of the corresponding input edge. -/
@[simp] theorem caiFuXZZMatchingEdgeIndex_val
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (edge : Fin input.val.val.toPlanarHomMixedCode.edges.length) :
    (caiFuXZZMatchingEdgeIndex input edge).val = edge.val := by
  simp [caiFuXZZMatchingEdgeIndex]

noncomputable def caiFuXZZMatchingVertexIndex
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    Fin input.val.val.toPlanarHomMixedCode.vertices ≃
      Fin (caiFuXZZMatchingRawCode input).left.length :=
  finCongr (by
    simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]
      using (caiFuXZZMatchingRawCode_leftLength input).symm)

@[simp] theorem caiFuXZZMatchingVertexIndex_val
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (vertex : Fin input.val.val.toPlanarHomMixedCode.vertices) :
    (caiFuXZZMatchingVertexIndex input vertex).val = vertex.val := by
  simp [caiFuXZZMatchingVertexIndex]

/-- Physical vertex and right-row indices are the public graph indices. -/
noncomputable def caiFuXZZMatchingIncidenceEquiv
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (input.val.val.toPlanarHomMixedCode.toMultiGraph
        input.val.to_planar_hom_mixed_planar_valid.1)
      (caiFuXZZMatchingIncidenceGraph input) where
  vertex := caiFuXZZMatchingVertexIndex input
  edge := caiFuXZZMatchingEdgeIndex input
  src_eq edge := by
    let original : Fin input.val.val.edges.length := ⟨edge.val, by
      simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]
        using edge.isLt⟩
    have h := caiFuXZZMatchingRawCode_firstEndpoint input original
    let row : Fin (caiFuXZZMatchingRawCode input).right.length :=
      ⟨edge.val, by
        rw [caiFuXZZMatchingRawCode_rightLength]
        exact original.isLt⟩
    have hrow : caiFuXZZMatchingEdgeIndex input edge = row := by
      apply Fin.ext
      simp [row]
    apply Fin.ext
    change (endpointVertex [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input)
      (caiFuXZZMatchingEdgeIndex input edge) 0).val = _
    rw [hrow]
    rw [caiFuXZZMatchingVertexIndex_val]
    simpa [row, original,
      CaiFuXZZCubicBipartitePlaneSource.toGraphCubic,
      CaiFuGWNandGraphCubicSource.ofDegree,
      PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      PlanarHom.Complexity.MixedCode.toMultiGraph] using congrArg Fin.val h
  dst_eq edge := by
    let original : Fin input.val.val.edges.length := ⟨edge.val, by
      simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]
        using edge.isLt⟩
    have h := caiFuXZZMatchingRawCode_secondEndpoint input original
    let row : Fin (caiFuXZZMatchingRawCode input).right.length :=
      ⟨edge.val, by
        rw [caiFuXZZMatchingRawCode_rightLength]
        exact original.isLt⟩
    have hrow : caiFuXZZMatchingEdgeIndex input edge = row := by
      apply Fin.ext
      simp [row]
    apply Fin.ext
    change (endpointVertex [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input)
      (caiFuXZZMatchingEdgeIndex input edge) 1).val = _
    rw [hrow]
    rw [caiFuXZZMatchingVertexIndex_val]
    simpa [row, original,
      CaiFuXZZCubicBipartitePlaneSource.toGraphCubic,
      CaiFuGWNandGraphCubicSource.ofDegree,
      PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      PlanarHom.Complexity.MixedCode.toMultiGraph] using congrArg Fin.val h

/-- Hall's occurrence matching transfers to the literal paid RawCode
vertex and right-row indices, with no graph quotient or edge sorting. -/
theorem caiFuXZZMatchingIncidenceGraph_existsPerfectMatching
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    ∃ M : Finset (Fin (caiFuXZZMatchingRawCode input).right.length),
      (caiFuXZZMatchingIncidenceGraph input).PerfectMatching M := by
  let i := caiFuXZZMatchingIncidenceEquiv input
  obtain ⟨M, hM⟩ :=
    caiFuXZZCubicBipartitePlaneSource_existsPerfectMatching input
  refine ⟨M.map i.edge.toEmbedding, ?_⟩
  exact (i.perfectMatching_map_iff M).mpr hM

/-- The public proper bipartition excludes loops in every physical
right row, regardless of whether a row is selected by the mask. -/
theorem caiFuXZZMatchingIncidenceGraph_noLoops
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (row : Fin (caiFuXZZMatchingRawCode input).right.length) :
    (caiFuXZZMatchingIncidenceGraph input).src row ≠
      (caiFuXZZMatchingIncidenceGraph input).dst row := by
  let i := caiFuXZZMatchingIncidenceEquiv input
  obtain ⟨side, hside⟩ := input.property.2
  obtain ⟨edge, rfl⟩ := i.edge.surjective row
  rw [i.src_eq, i.dst_eq]
  apply i.vertex.injective.ne
  intro hloop
  have h := hside ⟨edge.val, by
    simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]
      using edge.isLt⟩
  change side ((input.val.val.toGraph
      (Classical.choose input.val.property)).src _) ≠
    side ((input.val.val.toGraph
      (Classical.choose input.val.property)).dst _) at h
  have hproper : side
      ((input.val.val.toPlanarHomMixedCode.toMultiGraph
        input.val.to_planar_hom_mixed_planar_valid.1).src edge) ≠
      side ((input.val.val.toPlanarHomMixedCode.toMultiGraph
        input.val.to_planar_hom_mixed_planar_valid.1).dst edge) := by
    simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      PlanarCounting.Statement.GraphCode.toGraph,
      PlanarHom.Complexity.MixedCode.toMultiGraph] using h
  exact hproper (congrArg side hloop)

/-- The matching raw code has no loops. -/
theorem caiFuXZZMatchingRawCode_noLoops
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    NoLoops [3] [(1 : ℚ)] (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) :=
  caiFuXZZMatchingIncidenceGraph_noLoops input

end SymPlGH.Bridge
