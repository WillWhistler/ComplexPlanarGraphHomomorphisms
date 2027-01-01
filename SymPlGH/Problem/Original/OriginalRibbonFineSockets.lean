module

public import SymPlGH.Problem.Original.OriginalRibbonFineLanes
public import SymPlGH.Problem.Original.OriginalStripCapOpposition
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
/-!
# The ordered fine sockets of the original ribbon drawing

Each measured cap reads the actual fine ribbon endpoints in
its own open interval. The two ends of a single strand retain
the same original ribbon address and reverse their cap slots.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Kasteleyn PlaneDrawing

/-- The transverse lane written at a slot of the positive cap. -/
def ribbonCapLane (backward : Bool) {k : ℕ} (i : Fin k) : Fin k :=
  if backward then i.rev else i

namespace NumberedRimCapMeasure

variable {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}
variable (row : NumberedRimCapMeasure H cap) (a : J)

end NumberedRimCapMeasure

namespace PlaneDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {R : E → Set Plane}
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
variable (apart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
variable (width : E → ℕ)

end PlaneDrawing
end PlanarHom.MultiGraph
