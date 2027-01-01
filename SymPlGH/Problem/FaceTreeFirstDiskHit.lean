module

public import SymPlGH.Problem.ExteriorFirstContact
public import PlanarHom.OccurrenceKasteleynClippedRegions
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# First hit of the original access path on a contact circle

A retained access prefix keeps every original point and its
parameter order until the first hit of the closed disk. The
first hit lies on the boundary and before the old tree vertex.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RadialPottsAssemblyGeometry RibbonDrawing

/-- The first hit of a positive circle reached from outside. -/
structure AccessCircleHit (arc : C(I,Plane)) (center : Plane) (radius : ℝ) where
  parameter : I
  positive : 0 < parameter
  beforeCenter : parameter < 1
  point_on : rayLength (arc parameter - center) = radius
  earlier : ∀ t : I, t < parameter → radius < rayLength (arc t - center)

namespace AccessCircleHit

variable {arc : C(I,Plane)} {center : Plane} {radius : ℝ}

variable (hit : AccessCircleHit arc center radius)

end AccessCircleHit
end PlanarHom.MultiGraph
