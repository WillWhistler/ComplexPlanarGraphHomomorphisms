module

public import SymPlGH.Problem.Initial.InitialTraceCapOrder

/-!
# The two actual incoming caps at an original signed square

The reflected word reads the right original signed ribbon and
then the left one. The original square is a degree-two site,
so recutting its measured rim gives this exact cap order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.TwoSorted NativeSourceOneRoster
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (e : PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run
      x).val.success)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "node" => (.inr (.inl e) : V)
local notation "Wire" => CheckerboardNativeWire graph (run).success

/-- The original right and left cap appearances in their literal
order at the signed center. -/
def initialSignedSquareCaps : Fin 2 ≃ {a : Dart (Wire × Bool) // ((G).subdivide.dartPair a).1 = .inl (node)} :=
  finTwoEquiv.trans ((checkerboardNativeHostSocket graph (run).success (run).seed (node)).trans
    ((G).subdivideOriginalDartEquiv (node)).symm)

/-- Both measured ribbons are the actual incoming halves of the
pair of original signed occurrences. -/
theorem initialSignedSquareCaps_name (i : Fin 2) :
    (initialSignedSquareCaps D x e i).val.1 = (.inl (e,finTwoEquiv i),true) := by
  change ((checkerboardNativeSocketDart graph (run).success (run).seed (node) (finTwoEquiv i)).1,true) = _
  exact congrArg (fun a => (a,true))
    (checkerboardNativeSocketEnds_wire graph (run).success (run).seed (node) (finTwoEquiv i))

end SymPlGH.Record
