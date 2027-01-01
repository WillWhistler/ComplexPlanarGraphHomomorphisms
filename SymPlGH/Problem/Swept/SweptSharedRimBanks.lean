module

public import SymPlGH.Problem.Swept.SweptSharedRimAtGate
public import SymPlGH.Problem.RoundRimSplitWinding

/-!
# Split the measured word at the two original gate marks

Both bank words use the same placed lead word. The positions on
the original physical rim determine their order and membership,
even when one entire bank has no cut port.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.RoundRimRow

open Set unitInterval

end PlanarHom.MultiGraph.RoundRimRow

namespace PlanarHom.MultiGraph

open Set unitInterval

namespace PlaneDrawing.SweptSharedComponentRim

open SymPlGH Kasteleyn PlaneOrientation

variable {V E : Type} [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)

local notation "aug" => sweptWindowAugmentedDrawing D W clear row
local notation "Port" => D.SweptCutPort W
local notation "idx" => originalRimIndex (clear := clear) (row := row)
local notation "slot" => originalRimPortAt (clear := clear) (row := row)
local notation "N" => Nat.card (D.SweptWindowRimSite W)

end PlaneDrawing.SweptSharedComponentRim
end PlanarHom.MultiGraph
