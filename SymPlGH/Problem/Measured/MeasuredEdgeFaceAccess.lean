module

public import SymPlGH.Problem.Original.OriginalEdgeStrips

/-!
# Access a measured face from the original midpoint of an edge

The transverse arm runs in the original edge chart. Its open part
lies on the designated side of the measured strip and avoids the
graph when that strip reads exactly its original core.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)} {e : E} {R : Set Plane}
  (S : ExactDrawingEdgeStrip C e R)

/-- The open transverse side of the original strip chart. -/
def openSide (upper : Bool) : Set Plane :=
  S.chart '' (Ioo 0 1 ×ˢ if upper then Ioo 0 S.width else Ioo (-S.width) 0)

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
