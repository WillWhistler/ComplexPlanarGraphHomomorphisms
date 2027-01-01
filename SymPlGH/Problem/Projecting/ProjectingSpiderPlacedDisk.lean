module

public import SymPlGH.Problem.Projecting.ProjectingSpiderFlexibleDisk
public import PlanarHom.PlaneDrawingPolePlacement

/-!
# Placing a projecting-spider disk at a host vertex

A chosen gap point on the host's normalized port circle supplies a Cayley
chart. Strictly increasing chart heights give the local triangle chain its
port order. Inverse rotation, scaling and translation put the chain inside
the host vertex ball and return every port to its named host position.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry PlanarHom.CirclePoleChart unitInterval

noncomputable section

variable (k : ℕ) (height : Fin k → ℝ) (hheight : StrictMono height)
  (pole : Plane) (hpole : rayLength pole = 1)
  (center : Plane) {r : ℝ} (hr : 0 < r)

/-- Cayley heights of the host's normalized port directions. -/
def hostPortHeight (directions : Fin k → Plane) (i : Fin k) : ℝ :=
  PlanarHom.CirclePoleChart.height pole (directions i)

end
end SymPlGH.ProjectingSpider
