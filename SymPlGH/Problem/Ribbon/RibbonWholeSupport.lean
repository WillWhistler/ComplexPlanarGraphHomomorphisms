module

public import SymPlGH.Problem.Ribbon.RibbonCapLocalDisk

/-!
# The full ribbon contains every original point in its interior

The old path in a vertex disk reaches the centre of its incident
cap. That centre is interior to the union, and the open edge core
is interior to the strip itself.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Kasteleyn unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {R : E → Set Plane}

/-- Use the original whole disk or strip of a named ribbon cell. -/
def wholeRibbonCell (C : ∀ v, ExactDrawingVertexDisk D v (U v))
    (S : ∀ e, ExactDrawingEdgeStrip C e (R e)) : V ⊕ E → Set Plane :=
  Sum.elim (fun v => (C v).disk) (fun e => (S e).closedStrip)

/-- Every whole ribbon cell is closed. -/
theorem wholeRibbonCell_isClosed (S : ∀ e, ExactDrawingEdgeStrip C e (R e)) (b : V ⊕ E) :
    IsClosed (wholeRibbonCell C S b) := by
  cases b with
  | inl v => exact (homeomorphicClosedDisk_isCompact (C v).chart).isClosed
  | inr e =>
    change IsClosed (S e).closedStrip
    rw [(S e).closedStrip_eq_disk]
    exact (homeomorphicClosedDisk_isCompact (S e).diskChart).isClosed

end PlanarHom.MultiGraph.PlaneDrawing
