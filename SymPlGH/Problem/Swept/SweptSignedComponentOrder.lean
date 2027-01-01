module

public import SymPlGH.Problem.Swept.SweptComponentCapOrder
public import SymPlGH.Problem.Swept.SweptComponentRimOrientation

/-!
# The signed cap reads the exact numbered component word

The printed component retains the order of the original rim. The
original first mark fixes the cap's own linear cut in that order.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open Set unitInterval Kasteleyn BodyContour PlaneOrientation

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)] [DecidableEq (D.SweptRegionLabel W)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)
  {root : V ⊕ E} (P : D.SweptRegionCapPlacement W root)

local notation "Port" => D.SweptCutPort W
local notation "augmented" => D.sweptWindowAugmentedDrawing W clear row
local notation "label" => D.sweptRegionLabel W root
local notation "wanted" => componentWord (D.sweptCutComponent W) R.word (label)

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
