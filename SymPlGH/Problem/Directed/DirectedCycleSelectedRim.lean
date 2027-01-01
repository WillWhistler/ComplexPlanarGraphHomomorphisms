module

public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import PlanarHom.OccurrenceMatchingPorts

/-!
# A cycle rim as a selected subgraph on the original tracks

Each edge contributes its entire original occurrence. At a rim
vertex the two incidence directions of the cycle are the only
possible incident ports along that same selected rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn PlanarityLRRealization Set unitInterval

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G)

/-- The cycle on its literal original vertices and edges. -/
def selectedRim : SelectedSubgraph G where
  vertices := range c.vertex
  edges := range fun i => (c.dart i).1
  source_mem e := by
    rintro ⟨i,rfl⟩
    rcases named : c.dart i with ⟨d,sign⟩
    have first := c.tail_eq i
    have second := c.head_eq i
    rw [named] at first second
    change (G.src (c.dart i).1) ∈ range c.vertex
    rw [named]
    cases sign
    · exact ⟨_,second.symm⟩
    · exact ⟨_,first.symm⟩
  target_mem e := by
    rintro ⟨i,rfl⟩
    rcases named : c.dart i with ⟨d,sign⟩
    have first := c.tail_eq i
    have second := c.head_eq i
    rw [named] at first second
    change (G.dst (c.dart i).1) ∈ range c.vertex
    rw [named]
    cases sign
    · exact ⟨_,first.symm⟩
    · exact ⟨_,second.symm⟩

variable (D : PlaneDrawing G)

end PlanarHom.MultiGraph.DirectedSimpleCycle
