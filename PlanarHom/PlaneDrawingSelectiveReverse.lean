module

public import PlanarHom.PlaneDrawingReverse

/-!
# Reversing a chosen set of edge directions

The geometric image of an edge is unchanged when its curve parameter is
reversed. This works independently for each edge occurrence, including loops
and parallel edges.
-/

@[expose] public section

noncomputable section
open unitInterval
namespace PlanarHom.MultiGraph

variable {V E : Type*} (G : MultiGraph V E)

/-- Change the direction of precisely the edge occurrences selected by
`flip`, leaving vertex and occurrence labels untouched. -/
def reverseWhere (flip : E → Bool) : MultiGraph V E where
  src e := if flip e then G.dst e else G.src e
  dst e := if flip e then G.src e else G.dst e

namespace PlaneDrawing

def selectedParameter (b : Bool) : C(I, I) :=
  if b then ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  else ContinuousMap.id I

theorem selectedParameter_inside (b : Bool) (t : I)
    (ht : Inside t) : Inside (selectedParameter b t) := by
  cases b
  · simpa [selectedParameter] using ht
  · simpa [selectedParameter] using (inside_symm_iff t).2 ht

theorem selectedParameter_injective (b : Bool) :
    Function.Injective (selectedParameter b) := by
  cases b
  · intro x y h
    simpa [selectedParameter] using h
  · simpa [selectedParameter] using unitInterval.symm_bijective.injective

/-- A plane drawing can reverse a different subset of its edge curves
without changing any geometric support. -/
def reverseWhere {G : MultiGraph V E} (D : PlaneDrawing G)
    (flip : E → Bool) : PlaneDrawing (G.reverseWhere flip) where
  point := D.point
  point_injective := D.point_injective
  curve e := (D.curve e).comp (selectedParameter (flip e))
  curve_zero e := by
    cases h : flip e
    · simpa [MultiGraph.reverseWhere, selectedParameter, h] using D.curve_zero e
    · simpa [MultiGraph.reverseWhere, selectedParameter, h] using D.curve_one e
  curve_one e := by
    cases h : flip e
    · simpa [MultiGraph.reverseWhere, selectedParameter, h] using D.curve_one e
    · simpa [MultiGraph.reverseWhere, selectedParameter, h] using D.curve_zero e
  interior_injective e f s t hs ht heq := by
    have hs' := selectedParameter_inside (flip e) s hs
    have ht' := selectedParameter_inside (flip f) t ht
    obtain ⟨hef, hst⟩ := D.interior_injective e f
      (selectedParameter (flip e) s)
      (selectedParameter (flip f) t) hs' ht' heq
    subst f
    exact ⟨rfl, selectedParameter_injective (flip e) hst⟩
  interior_avoids e t ht v h := by
    exact D.interior_avoids e (selectedParameter (flip e) t)
      (selectedParameter_inside (flip e) t ht) v h

end PlaneDrawing

/-- Selective edge reversal preserves ordinary topological planarity. -/
theorem Planar.reverseWhere {G : MultiGraph V E}
    (h : G.Planar) (flip : E → Bool) :
    (G.reverseWhere flip).Planar := by
  obtain ⟨D⟩ := h
  exact ⟨D.reverseWhere flip⟩

end PlanarHom.MultiGraph
