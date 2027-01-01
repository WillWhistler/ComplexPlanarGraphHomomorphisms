module

public import PlanarHom.PlanarRootedTreeExtraction

/-!
# Separation of drawn edge trees

Two subdrawings with disjoint incident-vertex sets have disjoint geometric
supports. This converts the geometric premise of simultaneous tree collapse
into a finite incidence check.
-/

@[expose] public section

open Set unitInterval
namespace PlanarHom.MultiGraph
variable {V E : Type*} (G : MultiGraph V E)

def rootedEdgeVertexSet (r : V) (es : List E) : Set V :=
  {r} ∪ ⋃ e ∈ es, {G.src e, G.dst e}

namespace PlaneDrawing
variable {G}

theorem point_mem_drawnTreeSupport_iff (D : PlaneDrawing G)
    (r : V) (es : List E) (v : V) :
    D.point v ∈ D.drawnTreeSupport r es ↔ v ∈ G.rootedEdgeVertexSet r es := by
  simp only [drawnTreeSupport, rootedEdgeVertexSet, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨e,he,h⟩)
    · exact Or.inl (D.point_injective h)
    · rcases (D.point_mem_curve_range_iff v e).mp h with hv | hv
      · exact Or.inr ⟨e,he,Or.inl hv⟩
      · exact Or.inr ⟨e,he,Or.inr hv⟩
  · rintro (h | ⟨e,he,h⟩)
    · exact Or.inl (congrArg D.point h)
    · exact Or.inr ⟨e,he,(D.point_mem_curve_range_iff v e).mpr h⟩

/-- An intersection of drawn rooted edge supports forces a common graph
vertex in their incidence sets. -/
theorem common_vertex_of_tree_support_intersection
    (D : PlaneDrawing G) (r s : V) (es fs : List E)
    {x : Plane} (hx : x ∈ D.drawnTreeSupport r es)
    (hy : x ∈ D.drawnTreeSupport s fs) :
    (G.rootedEdgeVertexSet r es ∩ G.rootedEdgeVertexSet s fs).Nonempty := by
  simp only [drawnTreeSupport, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion] at hx hy
  rcases hx with hx | ⟨e,he,t,ht⟩
  · refine ⟨r,Or.inl rfl,?_⟩
    apply (D.point_mem_drawnTreeSupport_iff s fs r).mp
    simpa only [drawnTreeSupport, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_iUnion] using (hx ▸ hy)
  · have hsrc : G.src e ∈ G.rootedEdgeVertexSet r es := by
      simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion, Set.mem_insert_iff]
      exact Or.inr ⟨e,he,Or.inl rfl⟩
    have hdst : G.dst e ∈ G.rootedEdgeVertexSet r es := by
      simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion, Set.mem_insert_iff]
      exact Or.inr ⟨e,he,Or.inr rfl⟩
    by_cases ht0 : t = 0
    · refine ⟨G.src e,hsrc,?_⟩
      apply (D.point_mem_drawnTreeSupport_iff s fs (G.src e)).mp
      rw [← D.curve_zero e, ← ht0, ht]
      simpa only [drawnTreeSupport, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion] using hy
    by_cases ht1 : t = 1
    · refine ⟨G.dst e,hdst,?_⟩
      apply (D.point_mem_drawnTreeSupport_iff s fs (G.dst e)).mp
      rw [← D.curve_one e, ← ht1, ht]
      simpa only [drawnTreeSupport, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion] using hy
    have hti : Inside t := inside_of_ne_endpoints ht0 ht1
    rcases hy with hy | ⟨f,hf,u,hu⟩
    · exact False.elim (D.interior_avoids e t hti s (ht.trans hy))
    · by_cases hu0 : u = 0
      · have hh : D.curve e t = D.point (G.src f) := by
          rw [ht, ← hu, hu0, D.curve_zero]
        exact False.elim (D.interior_avoids e t hti (G.src f) hh)
      by_cases hu1 : u = 1
      · have hh : D.curve e t = D.point (G.dst f) := by
          rw [ht, ← hu, hu1, D.curve_one]
        exact False.elim (D.interior_avoids e t hti (G.dst f) hh)
      have hui : Inside u := inside_of_ne_endpoints hu0 hu1
      have hef := (D.interior_injective e f t u hti hui (ht.trans hu.symm)).1
      subst f
      refine ⟨G.src e,hsrc,?_⟩
      simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion, Set.mem_insert_iff]
      exact Or.inr ⟨e,hf,Or.inl rfl⟩

theorem drawnTreeSupport_disjoint_of_vertices
    (D : PlaneDrawing G) (r s : V) (es fs : List E)
    (h : Disjoint (G.rootedEdgeVertexSet r es)
      (G.rootedEdgeVertexSet s fs)) :
    Disjoint (D.drawnTreeSupport r es) (D.drawnTreeSupport s fs) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨v,hv⟩ := D.common_vertex_of_tree_support_intersection r s es fs hx hy
  exact (Set.disjoint_left.mp h) hv.1 hv.2

end PlaneDrawing
end PlanarHom.MultiGraph
