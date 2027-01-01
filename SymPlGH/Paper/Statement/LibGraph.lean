module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.Problem.AdjacentPairGraph

/-!
# Statement graphs and library graphs

The multigraphs and plane drawings of the public statement have the same fields as those of the
library, and a terminal drawing has the same fields as an ordered boundary drawing of the library.
This file gives the conversions in both directions.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement

/-- The statement multigraph with the incidences of a library multigraph. -/
def ofLibGraph {W E : Type} (G : PlanarHom.MultiGraph W E) : MultiGraph W E := ⟨G.src, G.dst⟩

/-- The library multigraph with the incidences of a statement multigraph. -/
def toLibGraph {W E : Type} (G : MultiGraph W E) : PlanarHom.MultiGraph W E := ⟨G.src, G.dst⟩

/-- An ordered boundary drawing of the library is a terminal drawing: the
fields are the same. -/
def TerminalDrawing.ofOrdered {n : ℕ} {V E : Type} {G : PlanarHom.MultiGraph (Fin n ⊕ V) E}
    (d : SymPlGH.OrderedBoundaryDrawing G) : TerminalDrawing (ofLibGraph G) where
  drawing :=
    { point := d.drawing.point
      point_injective := d.drawing.point_injective
      curve := d.drawing.curve
      curve_zero := d.drawing.curve_zero
      curve_one := d.drawing.curve_one
      interior_injective := d.drawing.interior_injective
      interior_avoids := d.drawing.interior_avoids }
  terminal_axis := d.boundaryAxis
  terminal_order := d.boundaryOrder
  inner_above := d.privateVertices
  curve_above := d.privateCurves

/-- A terminal drawing is an ordered boundary drawing of the library. -/
def TerminalDrawing.toOrdered {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}
    (d : TerminalDrawing G) : SymPlGH.OrderedBoundaryDrawing (toLibGraph G) where
  drawing :=
    { point := d.drawing.point
      point_injective := d.drawing.point_injective
      curve := d.drawing.curve
      curve_zero := d.drawing.curve_zero
      curve_one := d.drawing.curve_one
      interior_injective := d.drawing.interior_injective
      interior_avoids := d.drawing.interior_avoids }
  boundaryAxis := d.terminal_axis
  boundaryOrder := d.terminal_order
  privateVertices := d.inner_above
  privateCurves := d.curve_above

/-- A plane drawing of the library is a plane drawing of the statement. -/
def ofLibDrawing {V E : Type} {G : PlanarHom.MultiGraph V E}
    (d : PlanarHom.MultiGraph.PlaneDrawing G) :
    PlaneDrawing (ofLibGraph G) where
  point := d.point
  point_injective := d.point_injective
  curve := d.curve
  curve_zero := d.curve_zero
  curve_one := d.curve_one
  interior_injective := d.interior_injective
  interior_avoids := d.interior_avoids

end SymPlGH.Paper
