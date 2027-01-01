module

public import SymPlGH.Problem.White.WhiteBigonNumberedGateRim
public import SymPlGH.Problem.NamedSweptGateExit
/-!
# Fresh corridors at the two printed gates of a white bigon

The physical window is cut from the actual primal track of that
shore. A chart of the old wires gives a finite list of boundary
contacts to avoid when marking a new gate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim

open Set unitInterval PlanarHom PlanarHom.MultiGraph Kasteleyn
open PlanarHom.RadialPottsAssemblyGeometry

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
  {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
  {D : PlaneDrawing (source.checkerboardTrackGraph well)} {d : Fin current.dartCount}
  (J : NumberedWhiteBigonGateRim colour well state origin D d)

local notation "GateDart" => checkerboardWhiteBigonGateDart colour origin d

local notation "Shore" => checkerboardWhiteBigonGateSupport colour origin D d

/-- One original directed exit for each shore of this exact rim. -/
structure GatePair (obstacle : Set Plane) where
  gate : ∀ side : Bool, DirectedSweptGate D J.chart (Shore side)
  names : ∀ side, (gate side).dart = GateDart side
  clear : ∀ side, (gate side).gate.point ∉ obstacle
  localSupport : ∀ side, (gate side).gate.window ∩ D.support =
    (gate side).gate.window ∩ Shore side
  corridor : ∀ side, SweptGateExteriorCorridor (gate side).gate (D.support ∪ obstacle)
  distinct : (gate false).gate.point ≠ (gate true).gate.point

namespace GatePair

variable {J} {obstacle : Set Plane} (g : J.GatePair obstacle)

end GatePair

end SymPlGH.Source.MapCode.NumberedWhiteBigonGateRim
