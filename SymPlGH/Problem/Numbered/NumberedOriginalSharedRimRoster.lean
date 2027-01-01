module

public import SymPlGH.Problem.Numbered.NumberedRimPortRoster
public import SymPlGH.Problem.Swept.SweptSharedOriginalRimOrder

/-!
# Read original rim slots with their full numbered payload

A slot is occupied exactly when it has an original directed cut
port. Reordering the slots reads the measured shared word with
every attached payload at the same original address.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open SymPlGH Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)

local notation "aug" => sweptWindowAugmentedDrawing D W clear row
local notation "Port" => D.SweptCutPort W
local notation "index" => originalRimIndex (clear := clear) (row := row)

/-- The original rim slot names at most one directed cut flag. -/
def originalRimPortAt (i : Fin (Nat.card (D.SweptWindowRimSite W))) : Option Port :=
  Function.partialInv index i

variable [Finite E]

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
