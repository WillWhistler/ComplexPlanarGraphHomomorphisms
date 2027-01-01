module

public import SymPlGH.Problem.CommonRimEdges

/-!
# Subdivide a common rim at its ordered named sites

A parametrized simple closed rim is drawn as one loop. Subdivision
turns the specified times into named rim vertices, and the same
closed parameter intervals are then attached to each drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- The two endpoints of the closed rim name its same base vertex. -/
def rimLoopGraph : MultiGraph Unit Unit := ⟨fun _ => (),fun _ => ()⟩

/-- A simple closed trace is an ordinary loop drawing. -/
def rimLoopDrawing (rim : C(I,Plane)) (closed : rim 0 = rim 1)
    (simple : InjOn rim {t : I | Inside t}) (baseClear : ∀ t, Inside t → rim t ≠ rim 0) :
    PlaneDrawing rimLoopGraph where
  point _ := rim 0
  point_injective := fun _ _ _ => Subsingleton.elim _ _
  curve _ := rim
  curve_zero _ := rfl
  curve_one _ := closed.symm
  interior_injective _ _ _ _ hs ht same := ⟨Subsingleton.elim _ _,simple hs ht same⟩
  interior_avoids _ t ht _ := baseClear t ht

namespace OrderedEdgeCuts

variable (C : OrderedEdgeCuts Unit) (R : PlaneDrawing rimLoopGraph)
variable {V E S : Type} {G : MultiGraph V E} (D : S → PlaneDrawing G) (site : Unit ⊕ C.Cut → V)

/-- The rim pieces connect the literal common labels of their two cut rows. -/
def withRimSubdivisionGraph : MultiGraph V (E ⊕ C.Piece) :=
  G.withArcs (site ∘ (C.graph rimLoopGraph).src) (site ∘ (C.graph rimLoopGraph).dst)

theorem rim_piece_range_subset (a : C.Piece) :
    range ((C.drawing R).curve a) ⊆ range (R.curve ()) := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨⟨⟩,j⟩ := a
  exact ⟨C.parameter ⟨(),j⟩ t,rfl⟩

variable (named : ∀ s v, (C.drawing R).point v = (D s).point (site v))
variable (contact : ∀ s, range (R.curve ()) ∩ (D s).support ⊆ range ((D s).point ∘ site))

/-- A complete rim contact list places every boundary piece on the
common labelled graph and keeps its curve literally unchanged. -/
def withRimSubdivision (s : S) : PlaneDrawing (C.withRimSubdivisionGraph (G := G) site) :=
  PlaneDrawing.withCommonRim D (site ∘ (C.graph rimLoopGraph).src) (site ∘ (C.graph rimLoopGraph).dst)
    (C.drawing R).curve
    (fun s a => ((C.drawing R).curve_zero a).trans (named s _))
    (fun s a => ((C.drawing R).curve_one a).trans (named s _))
    (fun a => by
      intro u hu v hv same
      exact ((C.drawing R).interior_injective a a u v hu hv same).2)
    (fun s a t ht hit => by
      obtain ⟨v,h⟩ := contact s ⟨C.rim_piece_range_subset R a ⟨t,rfl⟩,hit⟩
      exact (C.drawing R).interior_avoids a t ht v (h.symm.trans (named s v).symm))
    (fun a b distinct => by
      apply disjoint_left.mpr
      rintro p ⟨u,hu,read⟩ ⟨v,hv,same⟩
      exact distinct ((C.drawing R).interior_injective a b u v hu hv (read.trans same.symm)).1) s

/-- Subdividing the rim keeps the vertex points. -/
@[simp] theorem withRimSubdivision_point (s : S) (v : V) :
    (C.withRimSubdivision R D site named contact s).point v = (D s).point v := rfl

/-- Subdividing the rim keeps the curves of original edges. -/
@[simp] theorem withRimSubdivision_original_curve (s : S) (e : E) :
    (C.withRimSubdivision R D site named contact s).curve (.inl e) = (D s).curve e := rfl

/-- Each new rim occurrence is the same parameter restriction of the
original loop in all the extended drawings. -/
@[simp] theorem withRimSubdivision_rim_curve (s : S) (a : C.Piece) :
    (C.withRimSubdivision R D site named contact s).curve (.inr a) =
      (R.curve a.1).comp (C.parameter a) := rfl

end OrderedEdgeCuts
end PlanarHom.MultiGraph
