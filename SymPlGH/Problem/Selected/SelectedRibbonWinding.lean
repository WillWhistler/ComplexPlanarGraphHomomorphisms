module

public import SymPlGH.Problem.Original.OriginalChildContour
public import SymPlGH.Problem.BasedBodyOrientation
public import SymPlGH.Problem.Selected.SelectedExposedCapWindow

/-!
# A measured ribbon graft preserves the based contour's winding

Each cap is removed at its literal parameter interval. The new
owner side of every untouched cap agrees in a neighbourhood
with the old measured plate.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {R : E → Set Plane}
  (C : ∀ v, ExactDrawingVertexDisk D v (U v)) (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

/-- An unused original cap on the body is entirely on its true
frontier. The local owner-side window supplies both assertions. -/
theorem selectedRibbon_exposedCap_onFrontier [Finite V] [Finite E]
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (T : SelectedSubgraph G) (d : Dart E)
    (tail : (G.dartPair d).1 ∈ T.vertices) (unused : d.1 ∉ T.edges)
    (H : Plane ≃ₜ Plane) (body : homeomorphicClosedDisk H = selectedRibbon C S T) (t : I) :
    (S d.1).capArc d.2 t ∈ frontier (homeomorphicClosedDisk H) := by
  obtain ⟨W,_,atCap,closedRead,openRead⟩ :=
    exists_selectedRibbon_capWindow C S verticesApart stripsApart T d.1 d.2 tail unused t
  have mark := (S d.1).capArc_on_frontier d.2 t
  have atOld : (S d.1).capArc d.2 t ∈ (C (G.dartPair d).1).disk :=
    (homeomorphicClosedDisk_isCompact _).isClosed.closure_subset mark.1
  have inBody : (S d.1).capArc d.2 t ∈ selectedRibbon C S T := (closedRead.superset ⟨atOld,atCap⟩).1
  have notInside : (S d.1).capArc d.2 t ∉ interior (selectedRibbon C S T) :=
    fun inside => mark.2 (openRead.subset ⟨inside,atCap⟩).1
  exact ⟨subset_closure (body.symm ▸ inBody),fun h => notInside (body ▸ h)⟩

end PlanarHom.MultiGraph.PlaneDrawing
