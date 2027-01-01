module

public import SymPlGH.Problem.Ribbon.RibbonWholeSupport

/-!
# The literal residual pieces outside a selected ribbon

A residual edge keeps its original two cut times. Its open core
misses every vertex plate and every selected band, and the two
contacts are on the selected ribbon's frontier.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

/-- Keep just the original disks and strips of a selected subgraph. -/
def selectedRibbon (T : SelectedSubgraph G) : Set Plane :=
  (⋃ v : T.vertices, (C v.val).disk) ∪ ⋃ e : T.edges, (S e.val).closedStrip

/-- The disk of a selected vertex lies in the selected ribbon. -/
theorem vertexDisk_subset_selectedRibbon (T : SelectedSubgraph G) {v : V} (live : v ∈ T.vertices) :
    (C v).disk ⊆ selectedRibbon C S T :=
  fun _ h => Or.inl (mem_iUnion.mpr ⟨⟨v,live⟩,h⟩)

end PlanarHom.MultiGraph.PlaneDrawing
