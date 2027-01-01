module

public import SymPlGH.Problem.Swept.SweptCellOriginalPieces
public import SymPlGH.Problem.DisjointExactVertexDisks
public import SymPlGH.Problem.Original.OriginalEdgeStrips
public import SymPlGH.Problem.Body.BodyResidualEdgeCores
public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder
public import SymPlGH.Problem.CutSubdivisionCouponRows

/-!
# Read the original measured rotation on a contained swept ribbon

Use the old labelled drawing's forward charts on the swept
region's exact vertex disks. The replacement keeps the original
cut parameters and places each selected strip inside the window.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlanarityLRRealization PlaneOrientation
open SymPlGH.Bridge.RotationWheel

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  [Finite V] [Finite E] [DecidableEq E]

local notation "Site" => V ⊕ E
local notation "Edge" => E × Bool
local notation "oldBody" => D.sweptRegionBody W

/-- One common forward ribbon on the actual selected drawing,
with all named local coupon rows, exact strips and the swept-cell bounds. -/
def HasSweptForwardCouponRibbon (rotation : RotationRows G.subdivide) : Prop :=
  ∃ A : Site → Set Plane, ∃ (plates : ∀ v, ExactDrawingVertexDisk D.subdivide v (A v)),
    ∃ U : Edge → Set Plane, ∃ (bands : ∀ e, ExactDrawingEdgeStrip plates e (U e)),
      ∃ references : ∀ v, NumberedRimCapMeasure (plates v).chart (outgoingRibbonCap bands v),
        (∀ v, rotation.row v ~r List.ofFn (fun i => ((references v).label i).val)) ∧
        (∀ v, planeSign (plates v).chart = 1) ∧
        Pairwise (fun v w => Disjoint (plates v).disk (plates w).disk) ∧
        Pairwise (fun e f => Disjoint (bands e).closedStrip (bands f).closedStrip) ∧
        (∀ e, D.subdivide.support ∩ (bands e).closedStrip = range (edgeCorePath plates e)) ∧
        ∀ T : SelectedSubgraph G.subdivide, T.vertices ⊆ (oldBody).vertices →
          T.edges ⊆ (oldBody).edges → selectedRibbon plates bands T ⊆ interior (homeomorphicClosedDisk W)

end PlanarHom.MultiGraph.PlaneDrawing

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Set unitInterval Kasteleyn PlanarityLRRealization SymPlGH.Bridge.RotationWheel

variable {V E : Type} {G : MultiGraph V E} [Finite V] [Finite E] [DecidableEq (Dart E)]

end PlanarHom.MultiGraph.OrderedEdgeCuts
