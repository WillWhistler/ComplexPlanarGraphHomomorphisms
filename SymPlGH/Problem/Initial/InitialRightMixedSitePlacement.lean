module

public import SymPlGH.Problem.Mixed.MixedEntranceSourceWord
public import SymPlGH.Problem.Initial.InitialRightRailRoles
public import SymPlGH.Problem.Initial.InitialRightSiteMeasuredCap
public import SymPlGH.Problem.Initial.InitialRightSiteMeasuredOrder
public import SymPlGH.Problem.Entrance.EntranceSourceCutRead

/-!
# Place the actual right site on the mixed original entrance atlas

The numbered signed arms use the selected source encodings. Both host
roles use their physical left rails. The complete right source uses
its original measured cap and exact directed half-lane names.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle NativeSourceOneRoster EntranceCompletion NativeRailPiece
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {divides : phasePeriod ∣ period} {twoPower : ∃ a : ℕ, phasePeriod = 2^a}
  {x : FieldedNonzeroConnectedInput D.residuePalette}
  {v : Fin x.val.val.val.val.graph.val.rightVertices}
  (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

abbrev InitialRightMixedSitePlacement.nativeEdges {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success ×
      Bool
open InitialRightMixedSitePlacement

local notation "input" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton input (run).success (run).seed
local notation "Wire" => CheckerboardNativeWire input (run).success
local notation "site" => (Sum.inl (Sum.inr v))
local notation "plate" => (Sum.inl site)
local notation "m" => initialRightSiteArmCount D x v
local notation "old" => F.originalRightInterleavedPiece
local notation "caps" => initialRightSiteCoarseCaps D x v
local notation "signed[" j "]" => initialRightSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialRightSitePhysicalHost D x v j k
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "positive" => initialRightSiteArmCount_pos D x v
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "enc[" j "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) tag[j]
local notation "Slots" => InterleavedRightSitePort DL DR C divides twoPower (one) m

abbrev rightSiteRails {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  let selected := ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
  checkerboardNativeRailSkeleton x.val.val.val.val.graph selected.success selected.seed

section OrderedCaps

variable {drawn : PlaneDrawing (rightSiteRails D x).subdivide} (A : ExactRibbonAtlas drawn)
  (row : ∀ e : nativeEdges D x, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  {U Kind Slot : Type} [Fintype Kind] [Fintype Slot] {unit : U}
  {source : U → PlacedCheckerboardSource D.residuePalette false true
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR unit original kind) {count : ℕ}
  (coupons : Fin count → FixedCoupon original kind)
  (first last : nativeEdges D x → Slot) (same : ∀ e, kind (first e) = kind (last e))

local notation "W" => mixedSignedComparisonWidths roster first last same
local notation "width" => mixedEntranceWidth W
local notation "before[" e "]" => roster.encoding (first e)
private abbrev placed (e : nativeEdges D x) := roster.entranceCompletion coupons (.inr ⟨(first e,last e),same e⟩)
private abbrev size (e : nativeEdges D x) :
    (roster.comparisonState (first e) (last e) (same e)).arity = W (e,true)+W (e,false) := rfl
local notation "J" => placed roster coupons first last same
local notation "sizes" => size roster first last same
local notation "Port" => EntranceSitePort (G) (width) plate
local notation "Shore" => mixedEntranceRailShore A row W J sizes ∘ mixedEntranceSeam (G) W plate

end OrderedCaps

variable (M : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas M.drawing.subdivide)
  (row : ∀ e : nativeEdges D x, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  {U Kind Slot : Type} [Fintype Kind] [Fintype Slot] {unit : U}
  {source : U → PlacedCheckerboardSource D.residuePalette false true
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR unit original kind) {count : ℕ}
  (coupons : Fin count → FixedCoupon original kind)
  (first last : nativeEdges D x → Slot) (same : ∀ e, kind (first e) = kind (last e))

local notation "W" => mixedSignedComparisonWidths roster first last same
local notation "width" => mixedEntranceWidth W
local notation "before[" e "]" => roster.encoding (first e)
local notation "J" => placed roster coupons first last same
local notation "sizes" => size roster first last same
local notation "Port" => EntranceSitePort (G) (width) plate
local notation "Shore" => mixedEntranceRailShore A row W J sizes ∘ mixedEntranceSeam (G) W plate

end SymPlGH.Record.OriginalRightSiteDecoder
