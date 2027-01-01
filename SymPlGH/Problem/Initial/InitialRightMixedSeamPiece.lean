module

public import SymPlGH.Problem.Initial.InitialRightMixedSitePlacement
public import SymPlGH.Problem.Initial.InitialRightMixedCurrents
public import SymPlGH.Problem.Initial.InitialMixedSourceCutRead
public import SymPlGH.Problem.Original.OriginalMixedOutletCurrents

/-!
# The original right site with all outgoing seam conditions

Its actual named paid outlets supply the original signed and
physical currents to the common ribbon atlas.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.rightVertices)
  (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)

abbrev InitialRightMixedSeamPiece.nativeEdges {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success ×
      Bool
open InitialRightMixedSeamPiece

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "node" => Sum.inl (Sum.inr v)
local notation "plate" => Sum.inl (node)
local notation "m" => initialRightSiteArmCount D x v
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "signed[" j "]" => initialRightSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialRightSitePhysicalHost D x v j k
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (one) m j
local notation "enc[" j "]" => (C.sourceOneRoster DL DR).encoding tag[j]
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "cut[" j "]" => initialMixedRightCutRead ML MR DL DR M C divides twoPower x v j
local notation "before[" e "]" => (roster).encoding ((slot) e)
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)
local notation "Port" => EntranceSitePort (G) (Width) (plate)
local notation "Slots" => InterleavedRightSitePort DL DR C divides twoPower (one) m
local notation "hostCharge" => fun (h : PublicBlackDart graph × Fin 2) =>
  if h.2 = 0 then (1 : D.residuePalette.PortCurrent) else -1

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)
  (row : ∀ e : nativeEdges D x, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

local notation "J" => fun e : nativeEdges D x =>
  (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : nativeEdges D x =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))
local notation "side" => mixedEntranceRailShore A row (W) (J) (size) ∘ mixedEntranceSeam (G) (W) (.inl (node))

end SymPlGH.Record
