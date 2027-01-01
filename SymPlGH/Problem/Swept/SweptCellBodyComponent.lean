module

public import SymPlGH.Problem.Swept.SweptCellNamedPorts
public import SymPlGH.Problem.Body.BodySpanningForest

/-!
# One connected old body in a swept cell

The component follows the original incidence graph with its boundary
contacts cut. Its residual edges and exterior leads are derived from
the same literal old occurrences.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (C : Plane ≃ₜ Plane)

/-- Restrict the interior old graph to the component of one of its
original vertices or inserted identity midpoints. -/
def sweptRegionComponent (root : V ⊕ E) : SelectedSubgraph G.subdivide where
  vertices := {v | (D.sweptRegionBody C).Reachable root v}
  edges := {e | e ∈ (D.sweptRegionBody C).edges ∧
    (D.sweptRegionBody C).Reachable root (G.subdivide.src e)}
  source_mem _ h := h.2
  target_mem e h := .trans h.2 (.forward e h.1)

end PlanarHom.MultiGraph.PlaneDrawing
