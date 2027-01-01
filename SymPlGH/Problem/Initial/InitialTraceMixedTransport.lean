module

public import SymPlGH.Core.Native.NativeSourceOneNetworkValue
public import SymPlGH.Problem.Initial.InitialMixedSourceOneAtlas
public import SymPlGH.Problem.Initial.InitialIncomingRibbons
public import SymPlGH.Problem.Mixed.MixedEntranceOriginalValue
public import SymPlGH.Problem.Mixed.MixedEntranceVertexPins

/-!
# Transport the original trace through the physical host pins
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.NativeOrderedRailPiece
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

local notation "Face" => CheckerboardNativeFace graph (run).seed
local notation "Host" => (PublicBlackDart graph × Fin 2)
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation
    "Raw" => EntranceWithHosts (fun a => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) a)).Index) (Fin q)
local notation "before[" e "]" => (roster).encoding ((slot) e)
local notation "after[" e "]" => ((roster).comparison ((slot) e) ((slot) e) rfl).1
local notation "FineOut" => EntranceWithHosts (fun a => Fin before[a].arity → Colour) (Fin 1 → Colour)
local notation "FineIn" => EntranceWithHosts (fun a => Fin after[a].arity → Colour) (Fin 1 → Colour)
local notation "outChart" => mixedEntranceChart (fun e => before[e].ambientInclusion)
local notation "inChart" => mixedEntranceChart (fun e => after[e].ambientInclusion)

variable (row : ∀ e : PublicNegativeEdge x.val.val.val.val.graph
      ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool,
    NumberedRimCapMeasure (A.vertex (.inr (.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (.inr (.inl e))))
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A row)
  (f : CheckerboardNativeFace x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run
      x).val.seed)

local notation "node" => (.inr (.inr f) : V)
local notation "n" => checkerboardNativeFaceWidth graph (run).seed f
local notation "Inlet" => {a : Wire // (G).dst a = node}
local notation "Outlet" => {a : Wire // (G).src a = node}
local notation "hostAt[" j "," k "]" => (publicCheckerboardContourSlots graph (run).success (run).seed
  (checkerboardNativeFaceSlot graph (run).seed f j),k)

omit [Nonempty (Fin q)] in
theorem nativeTrace_incomingHost (j : Fin n) (k : Fin 2) : (G).dst (.inr hostAt[j,k]) = node := by
  have named := initialTraceIncomingOrder_wire graph (run).success (run).seed f (j,k)
  exact (congrArg (G).dst named).symm.trans ((initialTraceIncomingOrder graph (run).success (run).seed f
      (j, k)).property)

/-- The unencoded trace reads the original ordered matrix units on
their literal singleton host wires. -/
def initialTraceOriginalValue (z : (e : Inlet) → (Raw) e.val) : ℂ :=
  ∏ j : Fin n,
    if (z ⟨.inr hostAt[j,1],nativeTrace_incomingHost x f j 1⟩ : Fin q) =
      (z ⟨.inr hostAt[finRotate n j,0],nativeTrace_incomingHost x f (finRotate n j) 0⟩ : Fin q)
    then 1 else 0

attribute [local irreducible] initialMixedSourceSlot

end SymPlGH.Record
