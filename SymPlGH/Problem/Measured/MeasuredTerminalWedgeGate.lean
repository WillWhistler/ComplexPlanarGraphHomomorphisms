module

public import SymPlGH.Problem.Measured.MeasuredTerminalRibbonPiece

/-!
# The directed gate at a black-bigon decoder's original input

The final part of the right decoder input is clipped at a strict
original time. Its affine chart isolates an actual rim crossing and
reads both transverse sides using the printed rational axis.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Kasteleyn Polygonal SymPlGH.Source
open PlanarHom.PlanarityLRRealization
open OrderedEdgeCuts

namespace SweptPhysicalGate

end SweptPhysicalGate

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]

/-- A gate on the short last part of one original decoder input.
Its old edge, terminal vertex and original curve parameter are
available without assigning a new word address to the cut. -/
structure MeasuredTerminalWedgeGate (D : PlaneDrawing G) (e : E) (H : Plane ≃ₜ Plane) (lower : I) where
  cut : {t : I // Inside t}
  later : lower < cut.val
  chart : Plane ≃ₜ Plane
  gate : DirectedSweptGate ((cutOne e cut).drawing D) H
    (range (((cutOne e cut).drawing D).curve ((cutOne e cut).terminalPiece e)))
  dart : gate.dart = ((cutOne e cut).terminalPiece e,true)
  middle : gate.time = PlaneDrawing.half
  original : gate.gate.point = D.curve e ((cutOne e cut).parameter ((cutOne e cut).terminalPiece e) gate.time)
  midpoint : gate.gate.point = chart (1/2,0)
  support : gate.gate.window ∩ D.support =
    gate.gate.window ∩ range (((cutOne e cut).drawing D).curve ((cutOne e cut).terminalPiece e))
  transverse : Plane ≃ₜ Plane
  radius : ℝ
  radius_pos : 0 < radius
  centre : transverse 0 = gate.gate.point
  box : gate.gate.window = transverse '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)
  rim : ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
    (transverse z ∈ frontier (homeomorphicClosedDisk H) ↔ z.1 = 0)
  approach : RationalPlanePoint
  approachInside : chart (rationalPointInPlane approach) ∈ interior (homeomorphicClosedDisk H) ∩ gate.gate.window
  inner : interior (homeomorphicClosedDisk H) ∩ gate.gate.window ⊆
    rationalRibbonChartSide chart terminalRibbonAxis (rationalChordSideProgram.run (approach,terminalRibbonAxis))
  outer : (homeomorphicClosedDisk H)ᶜ ∩ gate.gate.window ⊆
    rationalRibbonChartSide chart terminalRibbonAxis (!(rationalChordSideProgram.run (approach,terminalRibbonAxis)))

namespace MeasuredTerminalWedgeGate

variable {D : PlaneDrawing G} {e : E} {H : Plane ≃ₜ Plane} {lower : I}
  (W : MeasuredTerminalWedgeGate D e H lower)

end MeasuredTerminalWedgeGate

namespace PlaneDrawing

end PlaneDrawing

end PlanarHom.MultiGraph
