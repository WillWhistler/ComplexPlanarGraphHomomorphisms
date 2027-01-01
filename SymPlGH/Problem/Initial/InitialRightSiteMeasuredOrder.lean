module

public import SymPlGH.Problem.Initial.InitialRightSiteCapNames
public import SymPlGH.Problem.Entrance.EntranceGroupedCapPlacement
public import SymPlGH.Problem.Native.NativeExchangedMeasuredRows
public import SymPlGH.Problem.Measured.MeasuredOriginalAngularOrder
public import SymPlGH.Problem.ExactRibbonChartExtension

/-!
# The measured right cap follows the actual clock-zero rotation

The original exchanged graph and its subdivided outgoing arms
supply the same full cyclic word. A positive measured original
chart therefore supplies the paid site's exact cap order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeSourceOneRoster
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarHom.PlaneOrientation PlanarHom.MultiGraph.RibbonDrawing
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationWheel
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.rightVertices)

abbrev InitialRightSiteMeasuredOrder.input := x.val.val.val.val.graph
open InitialRightSiteMeasuredOrder
abbrev InitialRightSiteMeasuredOrder.state := ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
abbrev InitialRightSiteMeasuredOrder.chosen := (state D x).seed
abbrev InitialRightSiteMeasuredOrder.skeleton := checkerboardNativeRailSkeleton (input D x) (state D x).success (chosen D x)

/-- The exchanged native old graph at the actual seed clock. -/
def initialNativeExchangedRows : RotationRows (skeleton D x) :=
  checkerboardNativeExchangedRotationRows (input D x) (state D x).success (chosen D x)

local notation "site" => (Sum.inl (Sum.inr v))
local notation "m" => initialRightSiteArmCount D x v
local notation "caps" => initialRightSiteCoarseCaps D x v
local notation "oldPorts" => (skeleton D x).subdivideOriginalDartEquiv site

end SymPlGH.Record
