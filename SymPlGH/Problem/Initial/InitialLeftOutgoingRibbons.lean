module

public import SymPlGH.Problem.Initial.InitialLeftNumberedCaps
public import SymPlGH.Problem.Initial.InitialRightOutgoingRibbons

/-!
# The original outgoing wires of a left vertex

Each signed arm and its two host rails retain their positions from
the numbered boundary of the original site.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph Kasteleyn SymPlGH.Source
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "leftSite" => (.inl v : PublicExteriorSite graph)
local notation "site" => (Sum.inl (leftSite))
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph (leftSite))).length

/-- The outgoing wires of a left site. -/
def initialLeftSiteOutgoingOrder :
    Fin m × Fin 3 ≃ {e : CheckerboardNativeWire graph (run).success // (G).src e = site} :=
  (initialLeftSiteNumberedCaps D x v).trans (((G).subdivideOriginalDartEquiv site).trans
    (checkerboardNativeSiteOutgoing graph (run).success (run).seed (leftSite)))

/-- The numbered cap of an outgoing wire is its outgoing order on the first half. -/
theorem initialLeftSiteOutgoingOrder_half (p : Fin m × Fin 3) :
    (initialLeftSiteNumberedCaps D x v p).val.1 = ((initialLeftSiteOutgoingOrder D x v p).val,false) :=
  original_source_half_label («G» := G) (site) (initialLeftSiteNumberedCaps D x v p)
    (initialLeftSiteNumberedCaps_direction D x v p)

/-- The first outgoing wire of each arm is its signed wire. -/
theorem initialLeftSiteOutgoingOrder_signed (j : Fin m) :
    (initialLeftSiteOutgoingOrder D x v (j,0)).val = .inl (initialLeftSiteSignedRail D x v j) :=
  congrArg Prod.fst ((initialLeftSiteOutgoingOrder_half D x v (j,0)).symm.trans
    (initialLeftSiteNumberedCaps_signed D x v j))

/-- The remaining outgoing wires of each arm are physical wires. -/
theorem initialLeftSiteOutgoingOrder_physical (j : Fin m) (i : Fin 2) :
    (initialLeftSiteOutgoingOrder D x v (j,i.succ)).val = .inr (initialLeftSitePhysicalHost D x v j i) :=
  congrArg Prod.fst ((initialLeftSiteOutgoingOrder_half D x v (j,i.succ)).symm.trans
    (initialLeftSiteNumberedCaps_host D x v j i))

end SymPlGH.Record
