module

public import SymPlGH.Problem.Swept.SweptReversedCap
public import SymPlGH.Problem.Swept.SweptComponentCapOrder

/-!
# Put the measured cap in its printed original rim direction

The common first name fixes the cut. If the remaining original
marks run in the opposite direction, use the reflected geometric
cap with its own adjacent evaluations on the same original disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

open Set unitInterval Kasteleyn BodyContour

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)] {root : V ⊕ E}
  (P : D.SweptRegionCapPlacement W root)

local notation "Cut" => D.SweptCutPort W
local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort W

end PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement
