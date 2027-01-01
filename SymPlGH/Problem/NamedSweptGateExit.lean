module

public import SymPlGH.Problem.Swept.SweptPaidGateRoute
public import SymPlGH.Problem.Swept.SweptGateExteriorCorridor
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.Swept.SweptCrossingRoster
public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.RoundLegCrossing
public import SymPlGH.Problem.Swept.SweptProperArcPhysicalGate
/-!
# A paid exit on the original directed physical gate

The geometric meeting is read on the selected directed dart.
Its numeric address uses the same dart in the writer.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Kasteleyn SymPlGH.Source

variable {F A : Type} {Q : MultiGraph F A}

/-- A measured mark on a specified directed occurrence of the
original physical rim. -/
structure DirectedSweptGate (drawn : PlaneDrawing Q) (H : Plane ≃ₜ Plane) (physical : Set Plane) where
  gate : SweptPhysicalGate H H physical
  dart : Dart A
  time : I
  inside : Inside time
  reads : drawn.dartPath dart time = gate.point
  rim : range (drawn.curve dart.1) ⊆ frontier (homeomorphicClosedDisk H)

namespace DirectedSweptGate

variable {drawn : PlaneDrawing Q} {H : Plane ≃ₜ Plane} {physical obstacle : Set Plane}
  (g : DirectedSweptGate drawn H physical)

end DirectedSweptGate

namespace SweptSegmentChart.PaidGateRoute

variable {X E K : Type} [Fintype E] [Fintype K] {G : MultiGraph X E} {D : PlaneDrawing G}
  {C : Plane ≃ₜ Plane} {paths : K → Set Plane} {routes : SweptSegmentChart C paths}
  {bank : SweptSegmentChart C (fun e : E => range (D.curve e))}
  {P : routes.RouteContactCuts bank} {H : Plane ≃ₜ Plane} {shore : Bool → Set Plane} {own : Bool}
  {drawn : PlaneDrawing Q} (g : DirectedSweptGate drawn H (shore (!own)))
  {x : Plane} {path : Path x g.gate.point} {site : K}
  (R : routes.PaidGateRoute bank own g.gate path site P)

end SweptSegmentChart.PaidGateRoute
end PlanarHom.MultiGraph
