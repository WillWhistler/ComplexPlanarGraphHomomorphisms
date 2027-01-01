module

public import PlanarHom.PlanarEmbedding

/-!
# Add named arcs to the vertices of a plane drawing

Old vertices and curves stay fixed. Two added arcs may have
a common named endpoint. Their open parts stay disjoint.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable {V E J : Type} (G : MultiGraph V E)

/-- Extend the occurrence set by a family with the given endpoints. -/
def withArcs (src dst : J → V) : MultiGraph V (E ⊕ J) where
  src := Sum.elim G.src src
  dst := Sum.elim G.dst dst

namespace PlaneDrawing

variable {G} (D : PlaneDrawing G) (src dst : J → V) (arc : J → C(I,Plane))

/-- Draw the added arcs at their supplied common or disjoint
endpoints, requiring separation exactly on their interiors. -/
def withArcs (start : ∀ j, arc j 0 = D.point (src j)) (finish : ∀ j, arc j 1 = D.point (dst j))
    (simple : ∀ j, Set.InjOn (arc j) {t : I | Inside t})
    (clear : ∀ j t, Inside t → arc j t ∉ D.support)
    (apart : Pairwise fun i j => Disjoint (arc i '' {t : I | Inside t}) (arc j '' {t : I | Inside t})) :
    PlaneDrawing (G.withArcs src dst) where
  point := D.point
  point_injective := D.point_injective
  curve := Sum.elim D.curve arc
  curve_zero := Sum.rec D.curve_zero start
  curve_one := Sum.rec D.curve_one finish
  interior_injective := by
    rintro (e | i) (f | j) s t hs ht same
    · obtain ⟨ef,st⟩ := D.interior_injective e f s t hs ht same
      exact ⟨congrArg Sum.inl ef,st⟩
    · exact (clear j t ht (Or.inr (Set.mem_iUnion.mpr ⟨e,s,same⟩))).elim
    · exact (clear i s hs (Or.inr (Set.mem_iUnion.mpr ⟨f,t,same.symm⟩))).elim
    · by_cases ij : i = j
      · subst j
        exact ⟨rfl,simple i hs ht same⟩
      · exact (Set.disjoint_left.mp (apart ij) ⟨s,hs,rfl⟩ ⟨t,ht,same.symm⟩).elim
  interior_avoids := by
    rintro (e | i) t ht v same
    · exact D.interior_avoids e t ht v same
    · exact clear i t ht (Or.inl ⟨v,same.symm⟩)

end PlaneDrawing

end PlanarHom.MultiGraph
