module

public import SymPlGH.Problem.Initial.InitialRightOutgoingRibbons

/-!
# The original right source names its signed arms and physical hosts

Each numbered arm identifies one original signed carrier. The two
host roles identify the two physical rails of the actual paired black
angle, after the original exchanged rotation.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn
open scoped Classical

section Generic

variable (input : TwoSorted.PlaneInput)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
  (seed : PublicBlackDart input)

end Generic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.rightVertices)

local notation "input" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "well" => x.val.property.1.1
local notation "m" => initialRightSiteArmCount D x v
local notation "k" => m - 1
local notation "here" => (Sum.inr v)
local notation "wire" => initialRightSiteOutgoingOrder D x v

theorem InitialRightRailRoles.count : m = k+1 := by
  have positive := initialRightSiteArmCount_pos D x v
  omega
open InitialRightRailRoles

def InitialRightRailRoles.arm (j : Fin m) : CheckerboardPrintedArms input here :=
  checkerboardReversedSiteArmOrder input well (run).success here k (count D x v) (finCongr (count D x v) j)

/-- The exact original signed carrier at this numbered arm. -/
def initialRightSiteSignedRail (j : Fin m) : PublicNegativeEdge input (run).success × Bool :=
  (checkerboardSignedArmWires input (run).success).symm ⟨here,arm D x v j⟩

/-- The physical host rail of the actual exchanged black angle. -/
def initialRightSitePhysicalHost (j : Fin m) (b : Fin 2) : PublicBlackDart input × Fin 2 :=
  (checkerboardSiteLeafDarts input ⟨here, checkerboardExchangedSiteLeafPair input (run).success (run).seed here well
      (arm D x v j)⟩, b)

/-- Reading the original right arm in the outgoing equivalence
returns the same signed rail in the original wire alphabet. -/
theorem initialRightSiteOutgoingOrder_signed (j : Fin m) :
    ((wire) (j,0)).val = Sum.inl (initialRightSiteSignedRail D x v j) := by
  have cap := initialRightSiteCoarseCaps_arm D x v j
  have name := congrArg (fun a => a.1.1) cap
  change ((initialRightSiteCoarseCaps D x v (j,0)).val.1).1 =
    (checkerboardNativeSocketEnds input (run).success (run).seed ⟨.inl here,.inl (arm D x v j)⟩).1 at name
  rw [initialRightSiteOutgoingOrder_half,checkerboardNativeSocketEnds_wire] at name
  exact name

/-- Reading either host in the same outgoing equivalence
returns its original physical rail and original angle. -/
theorem initialRightSiteOutgoingOrder_physical (j : Fin m) (b : Fin 2) :
    ((wire) (j,b.succ)).val = Sum.inr (initialRightSitePhysicalHost D x v j b) := by
  have cap := initialRightSiteCoarseCaps_host D x v j b
  have name := congrArg (fun a => a.1.1) cap
  change ((initialRightSiteCoarseCaps D x v (j,b.succ)).val.1).1 =
    (checkerboardNativeSocketEnds input (run).success (run).seed
      ⟨.inl here, .inr (checkerboardExchangedSiteLeafPair input (run).success (run).seed here well (arm D x v j),
          b)⟩).1 at name
  rw [initialRightSiteOutgoingOrder_half,checkerboardNativeSocketEnds_wire] at name
  exact name

end SymPlGH.Record
