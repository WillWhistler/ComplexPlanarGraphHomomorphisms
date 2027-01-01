module

public import SymPlGH.Problem.Ordered.OrderedDetachedSeam
public import SymPlGH.Problem.BasedRimArc
public import SymPlGH.Problem.RoundRimArcCoordinates

/-!
# Cap intervals of retained connector bands

When a refinement assigns both marked ends of a block to the interior
of one child rim arc, the corresponding part of the original cap lies
on the same arc. A mark of the other child distinguishes the two ways
around the parent rim.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace PlanarHom.MultiGraph

open Set unitInterval Topology PlaneDrawing RibbonDrawing

end PlanarHom.MultiGraph

namespace SymPlGH.OrderedPortDrawing

open PlanarHom MultiGraph Set unitInterval

namespace DetachedSeamBand

variable {b : ℕ} {parent : Plane ≃ₜ Plane} {room : Bool → Plane ≃ₜ Plane}
    {link : Fin b → C(I,Plane)} (band : DetachedSeamBand parent room link)

end DetachedSeamBand

/-- The retained band reads the two old two-rail blocks in this order. -/
def pairedSeamLane (s : Bool) (i : Fin 2) : Fin 4 :=
  if s then Fin.natAdd 2 i else Fin.castAdd 2 i

/-- Both new child caps are actual subintervals of the original
four-lane band. Each contains its full ordered two-rail block. -/
structure DetachedSeamPairedCaps {parent : Plane ≃ₜ Plane}
    {room : Bool → Plane ≃ₜ Plane} {link : Fin 4 → C(I,Plane)}
    (band : DetachedSeamBand parent room link) (child : Bool → Plane ≃ₜ Plane) where
  lower : Bool → I
  upper : Bool → I
  separate : upper false < lower true
  atLane : ∀ s i, band.level (pairedSeamLane s i) ∈ Ioo (lower s) (upper s)
  onChild : ∀ s (y : I), y ∈ Icc (lower s) (upper s) →
    band.chart (0,y) ∈ frontier (homeomorphicClosedDisk (child s))

namespace DetachedSeamBand

variable {parent : Plane ≃ₜ Plane} {room : Bool → Plane ≃ₜ Plane} {link : Fin 4 → C(I,Plane)}

end DetachedSeamBand

end SymPlGH.OrderedPortDrawing
