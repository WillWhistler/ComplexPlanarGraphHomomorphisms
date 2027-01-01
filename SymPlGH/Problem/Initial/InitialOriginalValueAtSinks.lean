module

public import SymPlGH.Core.Native.NativeSourceOneWireContraction
public import SymPlGH.Problem.Initial.InitialSquareBankOriginalCoupons
public import SymPlGH.Problem.Initial.InitialOriginalSourceColumns

/-!
# Contract the original source columns by their receiving sites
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

local notation
    "Raw" => EntranceWithHosts (fun e => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) e)).Index) (Fin q)
local notation "K" => D.presentation.field.K

local notation "Site" => PublicExteriorSite graph
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Outlet[" v "]" => {e : Wire // (G).src e = .inl v}
local notation "Inlet[" v "]" => {e : Wire // (G).dst e = v}

local notation "coeff" => initialOriginalExteriorCoefficient MR DR M C divides twoPower x
local notation "columns" => initialOriginalExteriorColumn ML MR DL DR M C divides twoPower x

local notation "wireColumn" => initialOriginalWireColumn ML MR DL DR M C divides twoPower x

/-- Only the receiving squares and black contours have incoming
weights. At an exterior source the incoming boundary is empty. -/
def initialOriginalSinkWeight : ∀ v : V, ((e : Inlet[v]) → (Raw) e.val) → ℂ
  | .inl _, _ => 1
  | .inr (.inl s), pin => initialSquareOriginalValue ML MR DL DR M C divides twoPower x coupons measured A placed s pin
  | .inr (.inr f), pin => initialTraceOriginalValue ML MR DL DR M C divides twoPower x f pin

local notation "sink" => initialOriginalSinkWeight ML MR DL DR M C divides twoPower x coupons measured A placed
local notation
    "original" => initialSquareBankOriginalCoupons ML MR DL DR M C divides twoPower x coupons measured A placed

end SymPlGH.Record
