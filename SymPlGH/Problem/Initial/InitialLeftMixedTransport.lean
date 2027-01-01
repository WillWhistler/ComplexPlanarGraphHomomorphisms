module

public import SymPlGH.Problem.Initial.InitialLeftMixedSourceColumns
public import SymPlGH.Problem.Initial.InitialMixedSourceOneAtlas
public import SymPlGH.Problem.Mixed.MixedEntranceVertexPins
public import SymPlGH.Problem.Entrance.EntranceOriginalIncidenceColours
public import SymPlGH.Core.Native.NativeSourceOneNetworkValue
/-!
# Transport the retained left vertex through its original charts
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle FramedProductData RightEntranceCarriers NativeSourceOneRoster
open SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical Matrix BigOperators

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
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "site" => (Sum.inl (.inl v : PublicExteriorSite graph))
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Out" => {e : Wire // (G).src e = site}
local notation "atWire" => initialLeftSiteOutgoingOrder D x v
local notation "signed[" j "]" => initialLeftSiteSignedRail D x v j
local notation "host[" j "," k "]" => initialLeftSitePhysicalHost D x v j k
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "cut[" e "]" => (roster).encoding ((slot) e)
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (leftMirrorBase M.large divides) m j
local notation "enc[" j "]" => (roster).encoding (.inl tag[j])
local notation "read[" j "]" => initialMixedLeftCutRead ML MR DL DR M C divides twoPower x v j
local notation "Raw[" e "]" => EntranceWithHosts
  (fun s => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) s)).Index) (Fin q) e
local notation "Fine[" e "]" => EntranceWithHosts (fun s => Fin cut[s].arity → Colour) (Fin 1 → Colour) e

local notation "S" => PublicNegativeEdge graph (run).success
local notation "E" => (S × Bool)
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)
local notation "Port" => EntranceSitePort (G) (Width) (.inl (site))
local notation "Vertex" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "cutAfter[" e "]" => ((roster).comparison ((slot) e) ((slot) e) rfl).1
local notation "embed" => D.presentation.field.complexEmbedding
local notation "K" => D.presentation.field.K
local notation "rawValue" => originalLeftMixedSourceValue ML MR DL DR M C divides twoPower x v
local notation "armPins" => originalLeftMixedArmPins ML MR DL DR M C divides twoPower x v
local notation "hostPins" => originalLeftMixedHostPins ML MR DL DR M C divides twoPower x v
local notation "armType" => fun a => Fine[a]

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)
  (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)
  (row : ∀ e : PublicNegativeEdge x.val.val.val.val.graph
      ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool,
    NumberedRimCapMeasure (A.vertex (.inr (.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (.inr (.inl e))))
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A row)

end SymPlGH.Record
