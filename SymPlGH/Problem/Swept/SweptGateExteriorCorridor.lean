module

public import SymPlGH.Problem.Swept.SweptGateCrossing
public import SymPlGH.Problem.RadialExteriorAccessBand
public import PlanarHom.PolygonalSegmentIncidence

/-!
# A clean exterior strip at the original physical gate

The center of the strip is the exact outward collar leg of the
selected gate. The strip lies outside the swept disk and avoids
the prescribed retained support at every interior band parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

/-- The original physical point and the exterior tip are the two
ends of a strip with the exact radial midline. -/
structure SweptGateExteriorCorridor {H C : Plane ≃ₜ Plane} {physical : Set Plane}
    (gate : SweptPhysicalGate H C physical) (retained : Set Plane) where
  cut : I
  cut_pos : (0 : I) < cut
  midline : Path gate.point (homeomorphicDiskCollarArc H 2 gate.point cut)
  exactMidline : midline.toContinuousMap = initialBoundaryLeg (homeomorphicDiskCollarArc H 2 gate.point) cut
  simple : Function.Injective midline
  within : range midline ⊆ gate.window
  exterior : ∀ t : I, t ≠ 0 → midline t ∉ homeomorphicClosedDisk H ∪ retained
  band : C(I × I,Plane)
  source : ∀ s : I, band (0,s) = gate.point
  target : ∀ s : I, band (1,s) = midline 1
  center : ∀ t : I, band (t,PlaneDrawing.half) = midline t
  injective : ∀ p q : I × I, Inside p.1 → Inside q.1 → band p = band q → p = q
  clear : ∀ p : I × I, Inside p.1 →
    band p ∈ gate.window \ (homeomorphicClosedDisk H ∪ retained)

end PlanarHom.MultiGraph
