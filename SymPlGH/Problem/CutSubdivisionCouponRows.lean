module

public import SymPlGH.Problem.SubdividedCouponRows
public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder
public import SymPlGH.Problem.Ordered.OrderedCutIncidences
public import SymPlGH.Problem.Ordered.OrderedCutDartRows

/-!
# Exact original coupon rows after both subdivisions

The inherited rows use the actual directed first pieces and half-edges.
An original vertex is read from its old measured rays. At every added
cut and identity midpoint the literal two-port row determines its own
cyclic successor.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Set Kasteleyn PlaneDrawing PlanarityLRRealization PlaneOrientation
open SymPlGH.Bridge.RotationWheel

variable {V E : Type} {G : MultiGraph V E} [Finite E] [DecidableEq (Dart E)]
  {original : RotationRows G} (A : MeasuredPlaneDrawing original) (cuts : OrderedEdgeCuts E)
  [DecidableEq (Dart cuts.Piece)] [DecidableEq (Dart (cuts.Piece × Bool))]

local notation "D" => OrderedEdgeCuts.drawing cuts A.drawing
local notation "sites" => (V ⊕ cuts.Cut) ⊕ cuts.Piece
local notation "rotation" => MultiGraph.subdivideRows (cuts.graph G) (cuts.inheritedRows original)

variable {U : ((V ⊕ cuts.Cut) ⊕ cuts.Piece) → Set Plane} {R : (cuts.Piece × Bool) → Set Plane}
  (C : ∀ v, ExactDrawingVertexDisk (cuts.drawing A.drawing).subdivide v (U v))
  (S : ∀ e, ExactDrawingEdgeStrip (fun v => (C v).rayAligned) e (R e))

end PlanarHom.MultiGraph.OrderedEdgeCuts
