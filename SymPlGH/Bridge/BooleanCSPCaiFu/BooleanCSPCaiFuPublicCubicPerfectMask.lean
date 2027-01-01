module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPublicCubicMatchingPfaffianNonzero

/-!
# The paid mask on the original public cubic edge occurrence list

The source graph's proper bipartition ensures every physical edge row
is nonloop. Thus its Pfaffian graph differs only by the exact vertex
index cast, and the selector's bits are the source occurrence bits.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

private theorem bitKeepFinset_map_indexEquiv
    {n m : ℕ} (index : Fin n ≃ Fin m)
    (hval : ∀ edge, (index edge).val = edge.val)
    (mask : List Bool) :
    (bitKeepFinset mask : Finset (Fin n)).map index.toEmbedding =
      (bitKeepFinset mask : Finset (Fin m)) := by
  ext edge
  constructor
  · intro hmem
    obtain ⟨old, hold, heq⟩ := Finset.mem_map.mp hmem
    have hvalue : old.val = edge.val := by
      have h := congrArg Fin.val heq
      change (index old).val = edge.val at h
      rw [hval old] at h
      exact h
    apply (mem_bitKeepFinset mask edge).mpr
    simpa only [mem_bitKeepFinset, hvalue] using hold
  · intro hmem
    refine Finset.mem_map.mpr ⟨index.symm edge, ?_, by simp⟩
    have hvalue : (index.symm edge).val = edge.val := by
      have h := hval (index.symm edge)
      simpa using h.symm
    apply (mem_bitKeepFinset mask (index.symm edge)).mpr
    simpa only [mem_bitKeepFinset, hvalue] using hmem

noncomputable def caiFuXZZMatchingPfaffianGraph
    (input : CaiFuXZZCubicBipartitePlaneSource)
    {m : ℕ}
    (hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m) :
    PlanarHom.MultiGraph (Fin (2 * m))
      (Fin (caiFuXZZMatchingRawCode input).right.length) :=
  ⟨fun row => (allMatchingGraphEdges [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) hvertices row).source,
   fun row => (allMatchingGraphEdges [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) hvertices row).target⟩

/-- The Pfaffian graph has exactly the physical matching incidence of
the paid RawCode after reindexing its left vertices. -/
noncomputable def caiFuXZZMatchingPfaffianIncidenceEquiv
    (input : CaiFuXZZCubicBipartitePlaneSource)
    {m : ℕ}
    (hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (caiFuXZZMatchingIncidenceGraph input)
      (caiFuXZZMatchingPfaffianGraph input hvertices) where
  vertex := finCongr hvertices
  edge := Equiv.refl _
  src_eq row := by
    exact (allMatchingGraphEdges_endpoints_of_nonloop
      [3] [(1 : ℚ)] (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) hvertices row
      (caiFuXZZMatchingRawCode_noLoops input row)).1
  dst_eq row := by
    exact (allMatchingGraphEdges_endpoints_of_nonloop
      [3] [(1 : ℚ)] (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) hvertices row
      (caiFuXZZMatchingRawCode_noLoops input row)).2

/-- The paid mask is a perfect occurrence matching on the exact
public graph, transported by the literal row-index equivalence. -/
theorem caiFuXZZCubicBipartitePerfectMaskProgram_perfectMapped
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    let mask := caiFuXZZCubicBipartitePerfectMaskProgram.run input
    let source := input.val.val.toPlanarHomMixedCode.toMultiGraph
      input.val.to_planar_hom_mixed_planar_valid.1
    let i := caiFuXZZMatchingIncidenceEquiv input
    source.PerfectMatching
      ((bitKeepFinset mask : Finset
        (Fin (caiFuXZZMatchingRawCode input).right.length)).map
          i.edge.symm.toEmbedding) := by
  dsimp only
  obtain ⟨m, hvertices, hperfect⟩ :=
    caiFuXZZCubicBipartitePerfectMaskProgram_perfectSelection input
  let selected : Finset (Fin (caiFuXZZMatchingRawCode input).right.length) :=
    bitKeepFinset (caiFuXZZCubicBipartitePerfectMaskProgram.run input)
  let edges := allMatchingGraphEdges [3] [(1 : ℚ)]
    (caiFuXZZMatchingRawCode input)
    (caiFuXZZMatchingRawCode_wellFormed input) hvertices
  let graph := caiFuXZZMatchingPfaffianGraph input hvertices
  have hgraph : graph.PerfectMatching selected :=
    multigraphPerfectMatching_of_matchingPerfectSelection
      edges selected hperfect
  let j := caiFuXZZMatchingPfaffianIncidenceEquiv input hvertices
  have hphysical : (caiFuXZZMatchingIncidenceGraph input).PerfectMatching
      selected := by
    apply (j.perfectMatching_map_iff selected).mp
    simpa [j, caiFuXZZMatchingPfaffianIncidenceEquiv]
      using hgraph
  let i := caiFuXZZMatchingIncidenceEquiv input
  exact (i.symm.perfectMatching_map_iff selected).mpr hphysical

/-- The final mask is a perfect matching in the exact source graph's
original occurrence numbering. The selector pays for the whole mask;
the source's edge list is unchanged, including at length zero. -/
theorem caiFuXZZCubicBipartitePerfectMaskProgram_perfect
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (input.val.val.toPlanarHomMixedCode.toMultiGraph
      input.val.to_planar_hom_mixed_planar_valid.1).PerfectMatching
        (bitKeepFinset
          (caiFuXZZCubicBipartitePerfectMaskProgram.run input) :
          Finset (Fin input.val.val.toPlanarHomMixedCode.edges.length)) := by
  let i := caiFuXZZMatchingIncidenceEquiv input
  have h := caiFuXZZCubicBipartitePerfectMaskProgram_perfectMapped input
  have hval : ∀ row : Fin (caiFuXZZMatchingRawCode input).right.length,
      (i.edge.symm row).val = row.val := by
    intro row
    have hindex := caiFuXZZMatchingEdgeIndex_val input (i.edge.symm row)
    simpa [i, caiFuXZZMatchingIncidenceEquiv] using hindex.symm
  have hmap := bitKeepFinset_map_indexEquiv i.edge.symm hval
    (caiFuXZZCubicBipartitePerfectMaskProgram.run input)
  change (input.val.val.toPlanarHomMixedCode.toMultiGraph
    input.val.to_planar_hom_mixed_planar_valid.1).PerfectMatching
      ((bitKeepFinset
        (caiFuXZZCubicBipartitePerfectMaskProgram.run input) :
        Finset (Fin (caiFuXZZMatchingRawCode input).right.length)).map
          i.edge.symm.toEmbedding) at h
  rw [hmap] at h
  exact h

end SymPlGH.Bridge
