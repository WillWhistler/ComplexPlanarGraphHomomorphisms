module

public import SymPlGH.Problem.NativeSeam.NativeSeamSocketTypes
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry
public import SymPlGH.Problem.Initial.InitialRightSiteCapNames
public import SymPlGH.Problem.Initial.InitialRightInterleavedPiece
public import SymPlGH.Problem.Entrance.EntranceGroupedCapPlacement
public import SymPlGH.Problem.ExactRibbonChartExtension

/-!
# Fit the paid right entrance to the original measured disc

The original signed arm and each of its two host contacts keep
their numbered half-strip. The cap reindexing retains the selected
ports of the paid old vertex graph and their actual transverse order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel NativeSourceOneRoster NativeRailPiece
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

abbrev InitialRightSiteMeasuredCap.originalGraph {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  x.val.val.val.val.graph
open InitialRightSiteMeasuredCap

abbrev originalSeed {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val

abbrev originalRails {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  checkerboardNativeRailSkeleton (originalGraph D x) (originalSeed D x).success (originalSeed D x).seed

abbrev OriginalWire {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  CheckerboardNativeWire (originalGraph D x) (originalSeed D x).success

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  {x : FieldedNonzeroConnectedInput D.residuePalette}
  {v : Fin x.val.val.val.val.graph.val.rightVertices}
  (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

local notation "site" => (Sum.inl (Sum.inr v))
local notation "caps" => initialRightSiteCoarseCaps D x v
local notation "m" => initialRightSiteArmCount D x v
local notation "last" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "arm[" a "]" => rightTailArmLabel divides twoPower (last) m a
local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
private abbrev armSize (j : Fin m) := (enc[arm[j]]).arity
local notation "armSizeAt" => armSize (DL := DL) (DR := DR) (C := C)
  (divides := divides) (twoPower := twoPower) (x := x) (v := v)
local notation "old" => F.originalRightInterleavedPiece

private theorem printed (i : Fin (old).width) :
    (finSigmaFinEquiv ((old).order i)).val = i.val := by
  have rank (a : _) : ((old).order.symm a).val = (finSigmaFinEquiv a).val := rfl
  exact (rank ((old).order i)).symm.trans (congrArg Fin.val ((old).order.symm_apply_apply i))

variable {d : PlaneDrawing (originalRails D x).subdivide} (A : ExactRibbonAtlas d)
  (width : OriginalWire D x × Bool → ℕ)

local notation "plate" => (Sum.inl site)
local notation "row" => A.row plate

end SymPlGH.Record.OriginalRightSiteDecoder
