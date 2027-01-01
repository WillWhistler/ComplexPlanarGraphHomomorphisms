module

public import PlanarHom.RegularBipartiteMultiGraphMatching
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandPublicCubicCompiler

/-!
# An occurrence matching for the public cubic bipartite source

The selected edge occurrences retain their public order, including
parallel edges and the empty graph. This supplies the existence input
for the paid Pfaffian mask selector.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open PlanarCounting.Statement
open SymPlGH.GHStatement
open scoped Classical

/-- Every cubic bipartite plane source has a perfect matching. -/
theorem caiFuXZZCubicBipartitePlaneSource_existsPerfectMatching
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    ∃ M : Finset (Fin input.val.val.toPlanarHomMixedCode.edges.length),
      (input.val.val.toPlanarHomMixedCode.toMultiGraph
        input.val.to_planar_hom_mixed_planar_valid.1).PerfectMatching M := by
  let g := input.val.val.toPlanarHomMixedCode
  let G := g.toMultiGraph input.val.to_planar_hom_mixed_planar_valid.1
  obtain ⟨side, hside⟩ := input.property.2
  have hproper : ∀ e, side (G.src e) ≠ side (G.dst e) := by
    intro e
    have h := hside ⟨e.val, by simpa [g, GraphCode.toPlanarHomMixedCode] using e.isLt⟩
    change side ((input.val.val.toGraph (Classical.choose input.val.property)).src _) ≠
      side ((input.val.val.toGraph (Classical.choose input.val.property)).dst _) at h
    simpa [G, g, GraphCode.toPlanarHomMixedCode,
      GraphCode.toGraph, PlanarHom.Complexity.MixedCode.toMultiGraph] using h
  have hcubic : ∀ v, G.selectedDegree Finset.univ v = 3 := by
    intro v
    rw [PlanarHom.MultiGraph.selectedDegree_univ_eq_degree]
    rw [← PlanarHom.GraphDegreeMachines.degree_toMultiGraph g
      input.val.to_planar_hom_mixed_planar_valid.1]
    exact input.property.1 v
  exact G.existsPerfectMatching_of_cubic_bipartite side hproper hcubic

/-- In particular, the physical matching RawCode has an even left
vertex count once its left rows are indexed by the public vertices. -/
theorem caiFuXZZCubicBipartitePlaneSource_evenVertices
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    ∃ m : ℕ, input.val.val.vertices = 2 * m := by
  obtain ⟨M, hM⟩ :=
    caiFuXZZCubicBipartitePlaneSource_existsPerfectMatching input
  obtain ⟨m, hm⟩ :=
    (input.val.val.toPlanarHomMixedCode.toMultiGraph
      input.val.to_planar_hom_mixed_planar_valid.1).even_vertex_card_of_perfectMatching
        M hM
  rw [Fintype.card_fin] at hm
  exact ⟨m, hm⟩

end SymPlGH.Bridge
