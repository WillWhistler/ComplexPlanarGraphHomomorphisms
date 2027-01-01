module

public import SymPlGH.Problem.BasedRimChart
public import SymPlGH.Problem.RoundRimRecut
public import SymPlGH.Problem.RoundRimReverse
public import SymPlGH.Problem.Swept.SweptRegionCapBody

/-!
# The opposite measured cap on the same swept body

The reflected traversal retains the same tree, physical ports,
and original first lead. The residual pairs close in the reflected
order using the same geometric strips.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

open Set unitInterval Kasteleyn BodyContour

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)] {root : V ⊕ E}
  (P : D.SweptRegionCapPlacement W root)

local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort W
local notation "outgoing" => D.sweptCutOutgoing W

end PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement
