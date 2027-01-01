module

public import SymPlGH.Problem.Swept.SweptSharedComponentRim
public import SymPlGH.Problem.White.WhiteBigonAttachedCutLeads

/-!
# The original short arms from separated leads to their rim sites

Each arm is the reverse of the measured prefix of the same directed
old occurrence. It lies outside the trimmed disk after departure and
returns to its own original site on the old outer rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open Set unitInterval Kasteleyn RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (R : D.SweptSharedComponentRim W clear row)

local notation "aug" => sweptWindowAugmentedDrawing D W clear row
local notation "augGraph" => sweptWindowAugmentedGraph D W clear row
local notation "rim" => SelectedSubgraph.edges (sweptWindowRim D W clear row)
local notation "body" => sweptTrimmedDrawing W rim R.plates
local notation "Port" => D.SweptCutPort W

/-- The original site for this separated lead. Its forward old flag
is unchanged. -/
def outerSite (p : Port) : D.SweptWindowRimSite W :=
  ⟨D.sweptWindowCutSite W clear p,(SweptCutPort.read D W clear p).2.2⟩

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
