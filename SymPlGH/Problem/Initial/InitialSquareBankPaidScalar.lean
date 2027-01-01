module

public import SymPlGH.Problem.Initial.InitialSquareBankPaidQueryRead
public import SymPlGH.Problem.Initial.InitialSquareBankContraction
public import SymPlGH.Problem.Mixed.MixedEntranceOriginalScalar

/-!
# Exact normalization of the expanded source-one entrance

The original square removes its bare payment and acquires the payment
for its completed owner and both actual bank sources.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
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
  (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "S" => PublicNegativeEdge graph (run).success
local notation "E" => (S × Bool)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))

variable (placed : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured A coupons)
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Site" => EntrancePaidSite V E
local notation "Completion" => fun s : S => (placed.square s).completed
local notation "oldUnit[" s "]" => (((initialSharedSignedSquareState ML MR DL DR M C divides
  (placed.square s).left (placed.square s).right (placed.square s).leftPower (placed.square s).rightPower).state.scale :
      K))

attribute [local irreducible] initialMixedSourceSlot

/-- The bare square's payment comes from its original filled state.
All other retained vertices use their own local payment. -/
def initialSquareBankBareVertexPayment (oldPay : V → K) : V → K
  | .inr (.inl s) => oldUnit[s]
  | v => oldPay v

local notation "bare[" prior
    "]" => initialSquareBankBareVertexPayment ML MR DL DR M C divides twoPower x coupons measured A placed prior

private def priorPayment (oldPay : V → K) : Site → K
  | .inl v => bare[oldPay] v
  | .inr (.inl e) => ((J) e).owner.scale
  | .inr (.inr (e,false)) => (DL.paidPacketVacuum ((J) e).leftLabel).scale
  | .inr (.inr (e,true)) => (DR.paidPacketVacuum ((J) e).rightLabel).scale

local notation "prior[" pay "]" => priorPayment ML MR DL DR M C divides twoPower x coupons measured A placed pay
local notation "expanded[" pay "]" => initialSquareBankExpandedPayment ML MR DL DR M C divides twoPower x coupons
  measured A placed pay

local notation
    "Raw" => EntranceWithHosts (fun e => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) e)).Index)
  (Fin q)
local notation "before[" e "]" => (roster).encoding ((slot) e)
local notation "after[" e "]" => ((roster).comparison ((slot) e) ((slot) e) rfl).1
local notation
    "Added" => initialSquareBankEntranceGraph ML MR DL DR M C divides twoPower x coupons measured A placed old

/-- Each original vertex table is transported through the exact
source-one charts of its signed and physical host sockets. -/
def InitialSquareBankChartComparisonAt
    (T : ∀ v : V, EntranceCoupon (G).src (G).dst Raw v) (oldPay : V → K) (v : V) : Prop :=
  (mixedEntranceVertexTable A placed.row (roster) coupons (slot) (slot) (fun _ => rfl) old.old v).map embed =
    (embed (bare[oldPay] v) * (↑(entranceCouponGauge (G).src (G).dst
      (mixedEntranceUnits fun e => before[e].encoded.cut.gauge)
      (mixedEntranceUnits fun e => after[e].encoded.cut.gauge) v) : ℂ)) •
    encodedEntranceCoupon (G).src (G).dst (mixedEntranceChart fun e => before[e].ambientInclusion)
      (mixedEntranceChart fun e => after[e].ambientInclusion) T v

/-- One labelled comparison for each original coefficient. -/
def InitialSquareBankChartComparison
    (T : ∀ v : V, EntranceCoupon (G).src (G).dst Raw v) (oldPay : V → K) : Prop :=
  ∀ v, InitialSquareBankChartComparisonAt ML MR DL DR M C divides twoPower x coupons measured A placed old T oldPay v

section Query

variable {nv ns ne nh left right alphabet : ℕ}
  (vertex : Fin nv ≃ CheckerboardNativeCoupon x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.seed)
  (square : Fin ns ≃ PublicNegativeEdge x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success)
  (edge : Fin ne ≃ (PublicNegativeEdge x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool))
  (hosts : PublicBlackDart x.val.val.val.val.graph × Fin 2 ≃ Fin nh)
  (oldNames : EntranceFineLane
    (mixedSignedComparisonWidths (initialMixedSourceRoster ML MR DL DR M C divides)
      (initialMixedSourceSlot MR DR M C divides twoPower x)
      (initialMixedSourceSlot MR DR M C divides twoPower x) (fun _ => rfl)) ≃ Fin left ⊕ Fin right)
  (slots : (RightCarryLabel period phasePeriod ⊕ RightCarryLabel period phasePeriod) ≃ Fin alphabet)
  (fallbackRow : PaidEntranceTemplate D.presentation) (fallback : CompletedEntranceCoupon D.presentation)

end Query

end SymPlGH.Record
