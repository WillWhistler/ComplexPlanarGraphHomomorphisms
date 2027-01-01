module

public import SymPlGH.Problem.Initial.InitialNativeSitePorts
public import SymPlGH.Problem.Measured.MeasuredGroupedOldPorts
public import SymPlGH.Problem.Initial.InitialLeftSiteMarkedPacket

/-!
# The actual original left word on the common measured atlas

Every grouped original signed port is followed by its two original
host ports in the positive measured chart.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeSourceOneRoster
open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "leftSite" => (.inl v : PublicExteriorSite graph)
local notation "site" => Sum.inl (leftSite)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph leftSite)).length
local notation "k" => (m-1)

private alias liveSite := SymPlGH.Record.initialLeftSiteArmCount_pos

theorem InitialLeftSiteCapOrder.armCount : m = k+1 := by
  have positive := liveSite D x v
  omega
open InitialLeftSiteCapOrder

/-- The signed arm and both old hosts are the actual retained half
occurrences at the unchanged original left vertex. -/
def initialLeftSiteCoarseCaps :=
  initialNativeSiteCoarseCaps graph (run).success (run).seed leftSite k (armCount D x v)

end SymPlGH.Record
