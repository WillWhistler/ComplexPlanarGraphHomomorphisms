module

public import SymPlGH.Problem.Initial.InitialLeftSiteCapOrder
public import SymPlGH.Problem.Initial.InitialLeftSignedArmRoster

/-!
# The original left cap with its counted outlet numbers

The first cap of each triple is the old signed arm. Its next two
caps are the actual paired original physical host rails.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeSourceOneRoster SymPlGH.Source SymPlGH.Bridge.RotationWheel
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "host" => Sum.inl (site)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "k" => (m-1)

theorem InitialLeftNumberedCaps.size : m = k+1 := by
  have live := checkerboardNativeSiteArmCount_pos graph (run).success x.val.property.1.1 site (x.val.property.2 site)
  omega
open InitialLeftNumberedCaps

/-- Use the actual original arm count as the name of each triple. -/
def initialLeftSiteNumberedCaps :=
  (Equiv.prodCongr (finCongr (size D x v)) (Equiv.refl (Fin 3))).trans (initialLeftSiteCoarseCaps D x v)

/-- The physical rail of the old black visit paired with this
actual counted left arm, with the original polarity preserved. -/
def initialLeftSitePhysicalHost (j : Fin m) (i : Fin 2) : PublicBlackDart graph × Fin 2 :=
  initialNativeSiteHostRail graph (run).success (run).seed (site) k (size D x v) (finCongr (size D x v) j) i

set_option maxHeartbeats 600000 in
/-- The numbered caps of the initial left site are signed. -/
theorem initialLeftSiteNumberedCaps_signed (j : Fin m) :
    (initialLeftSiteNumberedCaps D x v (j,0)).val.1 = (.inl (initialLeftSiteSignedRail D x v j),false) :=
  initialNativeSiteCoarseCaps_signed graph (run).success (run).seed (site) k (size D x v) (finCongr (size D x v) j)

set_option maxHeartbeats 600000 in
/-- The numbered caps of the initial left site at a nonzero slot sit at the physical host on the
    false side. -/
theorem initialLeftSiteNumberedCaps_host (j : Fin m) (i : Fin 2) :
    (initialLeftSiteNumberedCaps D x v (j,i.succ)).val.1 = (.inr (initialLeftSitePhysicalHost D x v j i),false) :=
  initialNativeSiteCoarseCaps_host graph (run).success (run).seed (site) k (size D x v) (finCongr (size D x v) j) i

set_option maxHeartbeats 600000 in
/-- Every numbered cap of the initial left site has direction bit `true`. -/
theorem initialLeftSiteNumberedCaps_direction (p : Fin m × Fin 3) :
    (initialLeftSiteNumberedCaps D x v p).val.2 = true :=
  initialNativeSiteCoarseCaps_direction graph (run).success (run).seed (site) k (size D x v)
    (finCongr (size D x v) p.1,p.2)

end SymPlGH.Record
