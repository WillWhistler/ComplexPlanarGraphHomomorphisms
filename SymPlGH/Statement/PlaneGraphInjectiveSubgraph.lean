module

public import SymPlGH.Statement.PlanarCountingCore

/-!
# Plane drawings of incidence subgraphs

An injective map on vertices and edge occurrences can restrict a plane
drawing whenever it preserves both endpoints. This includes deleting
constraint leaves while retaining the original variable vertices.
-/

@[expose] public section

namespace PlanarCounting.Statement

variable {V E V' E' : Type}
    {G : MultiGraph V E} {H : MultiGraph V' E'}

/-- Restrict a plane drawing along an injective graph map. -/
def PlaneDrawing.of_injectiveGraphMap
    (drawing : PlaneDrawing G)
    (vertex : V' → V) (edge : E' → E)
    (hvertex : Function.Injective vertex)
    (hedge : Function.Injective edge)
    (hsrc : ∀ e, G.src (edge e) = vertex (H.src e))
    (hdst : ∀ e, G.dst (edge e) = vertex (H.dst e)) :
    PlaneDrawing H where
  point v := drawing.point (vertex v)
  point_injective := drawing.point_injective.comp hvertex
  curve e := drawing.curve (edge e)
  curve_zero e := by rw [drawing.curve_zero, hsrc]
  curve_one e := by rw [drawing.curve_one, hdst]
  interior_injective e f s t hs ht h := by
    obtain ⟨heq, hst⟩ :=
      drawing.interior_injective (edge e) (edge f) s t hs ht h
    exact ⟨hedge heq, hst⟩
  interior_avoids e t ht v :=
    drawing.interior_avoids (edge e) t ht (vertex v)

/-- Planarity passes to a graph represented by injective vertex and edge
occurrence maps, including empty edge sets and isolated vertices. -/
theorem MultiGraph.IsPlane.of_injectiveGraphMap
    (hplane : G.IsPlane)
    (vertex : V' → V) (edge : E' → E)
    (hvertex : Function.Injective vertex)
    (hedge : Function.Injective edge)
    (hsrc : ∀ e, G.src (edge e) = vertex (H.src e))
    (hdst : ∀ e, G.dst (edge e) = vertex (H.dst e)) :
    H.IsPlane := by
  obtain ⟨drawing⟩ := hplane
  exact ⟨drawing.of_injectiveGraphMap vertex edge
    hvertex hedge hsrc hdst⟩

end PlanarCounting.Statement
