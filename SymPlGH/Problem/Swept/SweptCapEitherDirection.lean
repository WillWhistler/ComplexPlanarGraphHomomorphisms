module

public import SymPlGH.Problem.Swept.SweptCapPrintedDirection

/-!
# Align a connected cap with either measured rim direction

The first old lead stays fixed. The cap on the same tree uses
its current contour or its actual reflected contour according
to the directed order of the retained original rim marks.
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
