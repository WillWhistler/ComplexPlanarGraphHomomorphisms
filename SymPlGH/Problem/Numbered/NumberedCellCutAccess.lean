module

public import SymPlGH.Problem.Measured.MeasuredCellCutSubdivision
public import SymPlGH.Problem.Measured.MeasuredEdgeFaceAccess

/-!
# Attach the measured access arms to a numbered route

Each interior contact uses the two sides of its own original edge
strip. The two exterior arms name the chosen start and finish.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

namespace RankedNamedCellRoute

variable {rows : List NamedCellBoundary} {rank : ℕ → ℕ}
  {source target : ℕ} {path : List NamedCellBoundary}

/-- A ranked cell route first visits its source. -/
theorem firstVisit (route : RankedNamedCellRoute rows rank source target path) :
    numberedCellVisit path target 0 = source := by
  cases route <;> rfl

end RankedNamedCellRoute
end SymPlGH.Bridge

namespace PlanarHom.MultiGraph

open Set unitInterval

end PlanarHom.MultiGraph

namespace SymPlGH.Record

open SymPlGH.Bridge SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {code : MapCode} {well : code.WellFormed}
  (align : EdgeOccurrenceAlignment code well G) (D : PlaneDrawing G)
  {support : V → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (support v)}
  {allowed : E → Set Plane} (strip : ∀ e, ExactDrawingEdgeStrip plate e (allowed e))

attribute [local irreducible] namedMapCellRouteProgram

end SymPlGH.Record
