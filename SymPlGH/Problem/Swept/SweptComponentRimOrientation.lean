module

public import SymPlGH.Problem.Swept.SweptSharedOriginalRimOrder

/-!
# Read the orientation of each component on the common old rim

The common measured traversal can use either physical direction.
Restricting it to a component and moving the gap to that component's
first port keeps that same direction at every retained port.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.RoundRimRow

variable {n : ℕ}

variable {A : Type} (index : A → Fin n) (old : Fin (n+1))

end PlanarHom.MultiGraph.RoundRimRow

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open Set unitInterval Kasteleyn BodyContour

variable {V E : Type} [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)
  [DecidableEq (D.SweptRegionLabel W)]

local notation "ambient" => D.sweptWindowAugmentedDrawing W clear row
local notation "index" => originalRimIndex (clear := clear) (row := row)
local notation "Port" => D.SweptCutPort W

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
