module

public import SymPlGH.Problem.HorizontalArcChart
public import SymPlGH.Problem.ClosedDiskFamilies

/-!
# An arc attached at one boundary point does not divide a region

In a horizontal chart, a thin rectangle along the free end has
a connected complement of the segment. The two local sides
communicate around that end.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Filter Metric

private abbrev rect (start radius : ℝ) : Set Plane :=
  Ioo (start-radius) (1+radius) ×ˢ Ioo (-radius) radius

end PlanarHom.MultiGraph
