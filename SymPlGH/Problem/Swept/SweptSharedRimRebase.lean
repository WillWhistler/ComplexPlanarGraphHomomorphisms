module

public import SymPlGH.Problem.Swept.SweptSharedOriginalRimOrder

/-!
# Base the shared contour at a named original lead

Only the measured base changes. The cap, plates, original lead
names, and trimmed drawing of every component are the same.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open Set unitInterval Kasteleyn CirclePoleChart RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)

local notation "aug" => sweptWindowAugmentedDrawing D W clear row
local notation "rim" => SelectedSubgraph.edges (sweptWindowRim D W clear row)
local notation "body" => sweptTrimmedDrawing W rim R.plates
local notation "Port" => D.SweptCutPort W

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
