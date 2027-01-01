module

public import SymPlGH.Problem.ChannelSquareCoordinates
public import SymPlGH.Problem.ChannelPairGraphValues
public import SymPlGH.Problem.RectangularChannelFamily
public import PlanarHom.PlanarNeighborhoods

/-!
# Rectangular realization of ordered boundary graphs

The change of coordinates preserves the graph, labels, and ordered
terminals. This allows the same Choi tensor to be composed by a
rectangular join or read at an ordered boundary cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {V E : Type}

namespace OrderedFourTerminalDrawing

variable {G : MultiGraph (Fin 4 ⊕ V) E} (D : OrderedFourTerminalDrawing G)

def abscissae : Fin 4 → ℝ := fun i => (D.drawing.point (.inl i)).1

theorem nonnegative_point (v : Fin 4 ⊕ V) : 0 ≤ (D.drawing.point v).2 := by
  rcases v with i | v
  · rw [D.boundaryAxis]
  · exact (D.privateVertices v).le

theorem nonnegative_curve (e : E) (t : I) : 0 ≤ (D.drawing.curve e t).2 := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [D.drawing.curve_zero]
    exact D.nonnegative_point _
  rcases eq_or_ne t 1 with rfl | h1
  · rw [D.drawing.curve_one]
    exact D.nonnegative_point _
  exact (D.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).le

/-- Transport the given drawing, with no change to the incidence graph. -/
def rectangle : ChannelRectangle G := by
  let f := axisToSquare D.abscissae
  have order : StrictMono D.abscissae := D.boundaryOrder
  have injective := axisToSquare_injOn order
  refine {
    drawing := {
      point := f ∘ D.drawing.point
      point_injective := by
        intro u v eq
        exact D.drawing.point_injective (injective (D.nonnegative_point u) (D.nonnegative_point v) eq)
      curve e := f.comp (D.drawing.curve e)
      curve_zero e := congrArg (fun p => f p) (D.drawing.curve_zero e)
      curve_one e := congrArg (fun p => f p) (D.drawing.curve_one e)
      interior_injective e g s t hs ht eq := D.drawing.interior_injective e g s t hs ht
        (injective (D.nonnegative_curve _ _) (D.nonnegative_curve _ _) eq)
      interior_avoids e t ht v eq := D.drawing.interior_avoids e t ht v
        (injective (D.nonnegative_curve _ _) (D.nonnegative_point _) eq) }
    corners := ?_
    privateVertices v := axisToSquare_inside order (D.privateVertices v)
    privateCurves e t ht := axisToSquare_inside order (D.privateCurves e t ht) }
  intro i
  change f (D.drawing.point (.inl i)) = _
  have p : D.drawing.point (.inl i) = (D.abscissae i, 0) :=
    Prod.ext rfl (D.boundaryAxis i)
  rw [p]
  exact axisToSquare_corner order i

end OrderedFourTerminalDrawing

variable {C : Type} [Fintype C]
open scoped Matrix

/-- Every projectively actual ordered-cut Choi tensor is a member
of the rectangular graph family with the same labels. -/
theorem PlanarChoiGraphValue.rectangular {tables : Set (Matrix C C ℂ)}
    {A : Matrix (C × C) (C × C) ℂ} (h : PlanarChoiGraphValue tables A) :
    RectangularChoiGraphValue tables A := by
  obtain ⟨V,E,vf,ef,G,⟨drawing⟩,W,hW,c,eq⟩ := h
  exact ⟨V,E,vf,ef,G,⟨drawing.rectangle⟩,W,hW,c,eq⟩

end SymPlGH
