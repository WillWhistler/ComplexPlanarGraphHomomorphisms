module

public import SymPlGH.Statement.PlaneGraphReverse

/-!
# Reorienting a selected set of plane multigraph edges

An edge occurrence can be traversed in either direction without
changing its geometric image. The choice may differ from edge to edge.
-/

@[expose] public section

namespace PlanarCounting.Statement

open unitInterval

/-- Reverse the orientation of the edges selected by `flip`. -/
def MultiGraph.reorient {V E : Type} (G : MultiGraph V E)
    (flip : E → Bool) : MultiGraph V E where
  src edge := if flip edge then G.dst edge else G.src edge
  dst edge := if flip edge then G.src edge else G.dst edge

/-- A plane drawing of a multigraph is a plane drawing of any reorientation, with the selected
    curves reversed. -/
def PlaneDrawing.reorient {V E : Type} {G : MultiGraph V E}
    (drawing : PlaneDrawing G) (flip : E → Bool) :
    PlaneDrawing (G.reorient flip) where
  point := drawing.point
  point_injective := drawing.point_injective
  curve edge := if flip edge then drawing.reverse.curve edge
    else drawing.curve edge
  curve_zero edge := by
    by_cases hflip : flip edge
    · simpa [MultiGraph.reorient, hflip,
        PlaneDrawing.reverse, MultiGraph.reverse] using
        drawing.reverse.curve_zero edge
    · simpa [MultiGraph.reorient, hflip,
        PlaneDrawing.reverse, MultiGraph.reverse] using
        drawing.curve_zero edge
  curve_one edge := by
    by_cases hflip : flip edge
    · simpa [MultiGraph.reorient, hflip,
        PlaneDrawing.reverse, MultiGraph.reverse] using
        drawing.reverse.curve_one edge
    · simpa [MultiGraph.reorient, hflip,
        PlaneDrawing.reverse, MultiGraph.reverse] using
        drawing.curve_one edge
  interior_injective := by
    intro edge other s t hs ht hcurve
    let parameter (e : E) (u : I) : I :=
      if flip e then unitInterval.symm u else u
    have hInside (e : E) {u : I} (hu : Inside u) :
        Inside (parameter e u) := by
      dsimp [parameter]
      by_cases hflip : flip e
      · simp [hflip, inside_symm_iff, hu]
      · simpa [hflip] using hu
    have hOriginal :
        drawing.curve edge (parameter edge s) =
          drawing.curve other (parameter other t) := by
      by_cases hfirst : flip edge <;>
        by_cases hsecond : flip other <;>
        simpa [parameter, hfirst, hsecond, PlaneDrawing.reverse]
          using hcurve
    obtain ⟨hedge, hparameter⟩ := drawing.interior_injective
      edge other _ _ (hInside edge hs) (hInside other ht) hOriginal
    subst other
    have hst : s = t := by
      by_cases hflip : flip edge
      · have hsymm : unitInterval.symm s = unitInterval.symm t := by
          simpa [parameter, hflip] using hparameter
        exact unitInterval.symm_bijective.injective hsymm
      · simpa [parameter, hflip] using hparameter
    exact ⟨rfl, hst⟩
  interior_avoids := by
    intro edge t ht vertex
    let parameter (u : I) : I :=
      if flip edge then unitInterval.symm u else u
    have hInside : Inside (parameter t) := by
      dsimp [parameter]
      by_cases hflip : flip edge
      · simpa [hflip, inside_symm_iff] using ht
      · simpa [hflip] using ht
    by_cases hflip : flip edge
    · simpa [parameter, hflip, PlaneDrawing.reverse] using
        drawing.interior_avoids edge (parameter t) hInside vertex
    · simpa [parameter, hflip, PlaneDrawing.reverse] using
        drawing.interior_avoids edge (parameter t) hInside vertex

/-- Reversing any selected set of edges of a plane multigraph gives a plane multigraph. -/
theorem MultiGraph.IsPlane.reorient {V E : Type}
    {G : MultiGraph V E} (hplane : G.IsPlane)
    (flip : E → Bool) : (G.reorient flip).IsPlane := by
  obtain ⟨drawing⟩ := hplane
  exact ⟨drawing.reorient flip⟩

/-- Reversing the same selected edges twice restores the original drawing. -/
theorem MultiGraph.IsPlane.of_reorient {V E : Type}
    {G : MultiGraph V E} (flip : E → Bool)
    (h : (G.reorient flip).IsPlane) : G.IsPlane := by
  have h' := h.reorient flip
  convert h' using 1
  cases G with
  | mk src dst =>
    simp only [MultiGraph.reorient]
    congr 1 <;> funext edge <;> cases flip edge <;> rfl

end PlanarCounting.Statement
