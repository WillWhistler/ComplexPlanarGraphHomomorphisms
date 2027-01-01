module

public import SymPlGH.Statement.PlanarCountingCore
public import PlanarHom.PlanarEmbedding

/-!
# Plane drawings across the two multigraph representations

The challenge statement and the copied Apache-licensed PlanarHom library
use identical finite multigraph and continuous-drawing data. This bridge
transfers the actual drawing, including all edge occurrences and isolates.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- The statement multigraph with the incidence maps of a PlanarHom graph. -/
def fromPlanarHomGraph {V E : Type}
    (G : PlanarHom.MultiGraph V E) : MultiGraph V E where
  src := G.src
  dst := G.dst

/-- A PlanarHom drawing is a drawing of the same statement multigraph. -/
def fromPlanarHomDrawing {V E : Type}
    {G : PlanarHom.MultiGraph V E}
    (d : PlanarHom.MultiGraph.PlaneDrawing G) :
    PlaneDrawing (fromPlanarHomGraph G) where
  point := d.point
  point_injective := d.point_injective
  curve := d.curve
  curve_zero := d.curve_zero
  curve_one := d.curve_one
  interior_injective := d.interior_injective
  interior_avoids := d.interior_avoids

/-- Ordinary planarity transfers without choosing a new drawing. -/
theorem fromPlanarHomGraph_isPlane {V E : Type}
    {G : PlanarHom.MultiGraph V E}
    (h : G.Planar) : (fromPlanarHomGraph G).IsPlane := by
  obtain ⟨d⟩ := h
  exact ⟨fromPlanarHomDrawing d⟩

/-- The statement multigraph with the incidence maps of a PlanarHom
graph. -/
def toPlanarHomGraph {V E : Type}
    (G : MultiGraph V E) : PlanarHom.MultiGraph V E where
  src := G.src
  dst := G.dst

/-- The same concrete drawing in the PlanarHom representation. -/
def toPlanarHomDrawing {V E : Type}
    {G : MultiGraph V E} (d : PlaneDrawing G) :
    PlanarHom.MultiGraph.PlaneDrawing (toPlanarHomGraph G) where
  point := d.point
  point_injective := d.point_injective
  curve := d.curve
  curve_zero := d.curve_zero
  curve_one := d.curve_one
  interior_injective := d.interior_injective
  interior_avoids := d.interior_avoids

/-- A statement plane drawing transfers to PlanarHom without changing
the vertex positions or edge curves. -/
theorem toPlanarHomGraph_planar {V E : Type}
    {G : MultiGraph V E} (h : G.IsPlane) :
    (toPlanarHomGraph G).Planar := by
  obtain ⟨d⟩ := h
  exact ⟨toPlanarHomDrawing d⟩

/-- A plane drawing restricts along injective maps of vertices and
edge occurrences that preserve both endpoints. -/
theorem planarHom_of_injectiveGraphMap
    {V E V' E' : Type}
    {G : PlanarHom.MultiGraph V E}
    {H : PlanarHom.MultiGraph V' E'}
    (hplane : G.Planar)
    (vertex : V' → V) (edge : E' → E)
    (hvertex : Function.Injective vertex)
    (hedge : Function.Injective edge)
    (hsrc : ∀ e, G.src (edge e) = vertex (H.src e))
    (hdst : ∀ e, G.dst (edge e) = vertex (H.dst e)) :
    H.Planar := by
  obtain ⟨drawing⟩ := hplane
  refine ⟨{
    point := drawing.point ∘ vertex
    point_injective := drawing.point_injective.comp hvertex
    curve := drawing.curve ∘ edge
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_
  }⟩
  · intro e
    simpa [Function.comp_def, hsrc e] using drawing.curve_zero (edge e)
  · intro e
    simpa [Function.comp_def, hdst e] using drawing.curve_one (edge e)
  · intro e f s t hs ht heq
    obtain ⟨hef, hst⟩ :=
      drawing.interior_injective (edge e) (edge f) s t hs ht heq
    exact ⟨hedge hef, hst⟩
  · intro e t ht v
    exact drawing.interior_avoids (edge e) t ht (vertex v)

end PlanarCounting.Statement
