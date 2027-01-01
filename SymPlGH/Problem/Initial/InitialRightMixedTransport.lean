module

public import SymPlGH.Problem.Initial.InitialRightMixedSitePlacement
public import SymPlGH.Problem.Initial.InitialRightMixedSourceColumns
public import SymPlGH.Problem.Mixed.MixedEntranceVertexPins
public import SymPlGH.Problem.Entrance.EntranceOriginalIncidenceColours
public import SymPlGH.Core.Native.NativeSourceOneNetworkValue
/-!
# Exact original right table for the mixed entrance query

The named source ports determine all pin colours in the placed circuit.
The transported table uses the actual chart and gauge on each original
signed strand and the singleton left coordinate on each host strand.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.OriginalRightSiteDecoder

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle NativeSourceOneRoster EntranceCompletion
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical Matrix BigOperators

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

abbrev InitialRightMixedTransport.nativeEdges {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success ×
      Bool
open InitialRightMixedTransport

local notation "input" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton input (run).success (run).seed
local notation "Wire" => CheckerboardNativeWire input (run).success
local notation "site" => (Sum.inl (Sum.inr v))
local notation "plate" => (Sum.inl site)
local notation "m" => initialRightSiteArmCount D x v
local notation "old" => F.originalRightInterleavedPiece
local notation "signed[" j "]" => initialRightSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialRightSitePhysicalHost D x v j k
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "enc[" j "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) tag[j]
local notation "Slots" => InterleavedRightSitePort DL DR C divides twoPower (one) m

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
private abbrev placed (e : nativeEdges D x) := roster.entranceCompletion coupons (.inr ⟨(first e,last e),same e⟩)
private abbrev size (e : nativeEdges D x) :
    (roster.comparisonState (first e) (last e) (same e)).arity = W (e,true)+W (e,false) := rfl
local notation "J" => placed roster coupons first last same
local notation "sizes" => size roster first last same

local notation "after[" e "]" => (roster.comparison (first e) (last e) (same e)).1
local notation "Colour" => Fin q ⊕ Fin q
local notation "Bef[" a "]" => EntranceWithHosts (H := PublicBlackDart input × Fin 2)
  (fun e => Fin (before[e]).arity → Colour) (Fin 1 → Colour) a
local notation "Raw" => EntranceWithHosts (H := PublicBlackDart input × Fin 2)
  (fun e => NativeOriginalSegment.Index (original (kind (first e)))) (Fin q)
local notation "embed" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K

variable (armRead : ∀ j : Fin (initialRightSiteArmCount D x v),
  EntranceSourceCutRead (roster.encoding (first (initialRightSiteSignedRail D x v j))).word
    ((C.sourceOneRoster DL DR).encoding
      (rightTailArmLabel divides twoPower (nativeSourceOne C.large) (initialRightSiteArmCount D x v) j)).word
    (roster.encoding (first (initialRightSiteSignedRail D x v j))).ambientInclusion
    ((C.sourceOneRoster DL DR).encoding
      (rightTailArmLabel divides twoPower (nativeSourceOne C.large) (initialRightSiteArmCount D x v)
          j)).ambientInclusion
    (roster.encoding (first (initialRightSiteSignedRail D x v j))).encoded.cut.gauge
    ((C.sourceOneRoster DL DR).encoding
      (rightTailArmLabel divides twoPower (nativeSourceOne C.large) (initialRightSiteArmCount D x v)
          j)).encoded.cut.gauge)

local notation "Out" => {e : Wire // (G).src e = site}
local notation "Port" => EntranceSitePort (G) (width) plate
local notation "atWire" => initialRightSiteOutgoingOrder D x v

end SymPlGH.Record.OriginalRightSiteDecoder
