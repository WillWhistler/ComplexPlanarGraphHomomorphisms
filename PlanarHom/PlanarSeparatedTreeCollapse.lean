module

public import PlanarHom.PlanarRootedTreeExtraction
public import PlanarHom.SeparatedPlaneCollapses

/-!
# Simultaneous collapse of disjoint drawn trees

Rooted edge lists give genuine embedded trees in a polygonal drawing. For each
tree, the compact union of the other trees can be held fixed during its local
collapse. The separated-collapse composition theorem then identifies exactly
the points in each tree, with no cross-component identifications.
-/

@[expose] public section

noncomputable section
open Set
namespace PlanarHom.MultiGraph

variable {X A ι : Type*} {G : MultiGraph X A}

namespace PlaneDrawing

/-- A drawn finite list of edges together with its root has compact support. -/
theorem isCompact_drawnTreeSupport (D : PlaneDrawing G)
    [Finite A] (r : X) (es : List A) :
    IsCompact (D.drawnTreeSupport r es) := by
  classical
  unfold drawnTreeSupport
  apply isCompact_singleton.union
  exact (Set.toFinite {e : A | e ∈ es}).isCompact_biUnion
    (fun e _ => isCompact_range (D.curve e).continuous)

end PlaneDrawing

/-- Pairwise separated rooted trees admit a single proper plane map whose
only nontrivial fibers are those trees. -/
theorem PolygonalDrawing.exists_separatedTreeCollapse
    [Fintype ι] [DecidableEq ι] [Finite A]
    (D : PolygonalDrawing G) (root : ι → X) (edges : ι → List A)
    (horder : ∀ i, G.RootedInsertionOrder (root i) (edges i))
    (hdis : ∀ i j, i ≠ j →
      Disjoint (D.drawing.drawnTreeSupport (root i) (edges i))
        (D.drawing.drawnTreeSupport (root j) (edges j))) :
    Nonempty (SeparatedPlaneCollapse
      (fun i => D.drawing.drawnTreeSupport (root i) (edges i)) Finset.univ) := by
  classical
  let S : ι → Set Plane := fun i => D.drawing.drawnTreeSupport (root i) (edges i)
  have hlocal (i : ι) : ∃ c : Plane, ∃ C : ProperPlaneCollapse (S i) c,
      ∀ j, j ≠ i → ∀ x ∈ S j, C.map x = x := by
    let K : Set Plane := ⋃ j : {j : ι // j ≠ i}, S j.val
    have hK : IsCompact K :=
      isCompact_iUnion (fun j => D.drawing.isCompact_drawnTreeSupport
        (root j.val) (edges j.val))
    have hdisK : Disjoint K (S i) := by
      rw [Set.disjoint_left]
      intro x hx hi
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact (Set.disjoint_left.mp (hdis j.val i j.property)) hj hi
    obtain ⟨C,hfix⟩ := D.exists_rootedTree_properCollapse
      (root i) (edges i) (horder i) hK hdisK
    refine ⟨D.drawing.point (root i),C,?_⟩
    intro j hji x hx
    exact hfix x (Set.mem_iUnion.mpr ⟨⟨j,hji⟩,hx⟩)
  exact SeparatedPlaneCollapse.exists_full hdis hlocal

end PlanarHom.MultiGraph
