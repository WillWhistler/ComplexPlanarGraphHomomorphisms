module

public import SymPlGH.Problem.Swept.SweptSharedRimRebase
public import SymPlGH.Problem.Swept.SweptComponentRimOrientation
public import SymPlGH.Problem.Numbered.NumberedOriginalSharedRimRoster

/-!
# Read the shared rim from one printed original gap

The chosen gap determines the complete contact word in the same
positive orientation. Empty sides and empty cut rosters use the
same read. All measured contact names are retained.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.RoundRimRow

end PlanarHom.MultiGraph.RoundRimRow

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open SymPlGH Set unitInterval Kasteleyn PlaneOrientation

variable {V E : Type} [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)

local notation "aug" => sweptWindowAugmentedDrawing D W clear row
local notation "Port" => D.SweptCutPort W
local notation "idx" => originalRimIndex (clear := clear) (row := row)
local notation "slot" => originalRimPortAt (clear := clear) (row := row)
local notation "N" => Nat.card (D.SweptWindowRimSite W)

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
