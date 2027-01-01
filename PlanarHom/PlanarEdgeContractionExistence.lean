module

public import PlanarHom.PlanarRootedTreeExtraction

/-!
# Planarity of an edge contraction

The rooted-tree collapse applied to a one-edge tree has exactly the fibers
required by `PlaneDrawing.EdgeCollapse`. This supplies a drawing of every
nonloop edge contraction, including loops formed by parallel occurrences.
-/

@[expose] public section

noncomputable section
open Set
namespace PlanarHom.MultiGraph
variable {V E : Type*} (G : MultiGraph V E)

/-- A nonloop edge, oriented from its source, is a rooted one-edge tree. -/
theorem rootedInsertionOrder_singleton (e : E) (hne : G.src e ≠ G.dst e) :
    G.RootedInsertionOrder (G.src e) [e] := by
  intro pre f post h
  have hlen : pre.length = 0 := by
    have hl := congrArg List.length h
    simp at hl
    omega
  have hpre : pre = [] := List.length_eq_zero_iff.mp hlen
  subst pre
  have hf : f = e := by
    simp only [List.nil_append] at h
    injection h with he _
    exact he.symm
  subst f
  exact ⟨Or.inl rfl, Ne.symm hne, by simp⟩

namespace PlaneDrawing
variable {G}

/-- The singleton rooted-tree support is the closed drawn edge. -/
theorem drawnTreeSupport_singleton (D : PlaneDrawing G) (e : E) :
    D.drawnTreeSupport (G.src e) [e] = Set.range (D.curve e) := by
  ext x
  simp only [drawnTreeSupport, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion, List.mem_singleton]
  constructor
  · rintro (h | ⟨f, rfl, hx⟩)
    · subst x
      exact ⟨0, D.curve_zero e⟩
    · exact hx
  · intro hx
    exact Or.inr ⟨e, rfl, hx⟩

end PlaneDrawing

/-- Every edge contraction of a finite plane multigraph along a nonloop edge
is itself plane. Parallel edges are retained as loop occurrences. -/
theorem Planar.contractEdge {G : MultiGraph V E} [Finite V] [Finite E]
    (hG : G.Planar) (e : E) (hne : G.src e ≠ G.dst e) :
    (G.contractEdge e hne).Planar := by
  obtain ⟨D⟩ := hG.exists_polygonalDrawing
  obtain ⟨C, _⟩ := D.exists_rootedTree_properCollapse (G.src e) [e]
    (G.rootedInsertionOrder_singleton e hne) isCompact_empty (by simp)
  let C' : D.drawing.EdgeCollapse e :=
    { map := C.map
      fibers := by
        intro x y
        simpa only [D.drawing.drawnTreeSupport_singleton e] using C.fibers x y }
  exact ⟨C'.drawing hne⟩

end PlanarHom.MultiGraph
