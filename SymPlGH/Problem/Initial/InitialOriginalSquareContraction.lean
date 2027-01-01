module

public import SymPlGH.Problem.Initial.InitialOriginalWireColumns
public import SymPlGH.Problem.Initial.InitialSquareClassWeights
public import SymPlGH.Problem.Initial.InitialSquareMixedTransport

/-!
# Contract the signed square on its two original arm coordinates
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

local notation
    "Raw" => EntranceWithHosts (fun e => (initialMixedOriginalSegment ML MR DL DR M C divides ((slot) e)).Index) (Fin q)
local notation "K" => D.presentation.field.K

local notation "Site" => PublicExteriorSite graph
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Outlet[" v "]" => {e : Wire // (G).src e = .inl v}
local notation "Inlet[" v "]" => {e : Wire // (G).dst e = v}

open SymPlGH.Envelope SymPlGH.TwoSorted.RightCarryLabel

variable (σ : PublicExteriorSite x.val.val.val.val.graph → Fin q) (s : PublicNegativeEdge x.val.val.val.val.graph
  ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success)

local notation "column" => initialOriginalWireColumn ML MR DL DR M C divides twoPower x σ
local notation "square" => placed.square s
local notation "SquareIn" => Inlet[(.inr (.inl s))]
local notation "incoming" => initialSquareIncomingOrder graph (run).success (run).seed s
local notation "oldSegment" => initialMixedOriginalSegment ML MR DL DR M C divides
local notation "rawIndex" => fun tag => NativeOriginalSegment.Index ((oldSegment) tag)
local notation "leftPhase" => (fun u : Fin q => (show K from fieldReaderPhase MR.control.conjugate
  (rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2) q u))
local notation "rightPhase" => fieldReaderPhase DR.control.conjugate
  (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) q
local notation
    "leftClass" => fieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2)
local notation "rightClass" => fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "leftSite" => publicBlockFaceHost graph (publicBlockEdgeDart graph s.val true)
local notation "rightSite" => publicBlockFaceHost graph (publicBlockEdgeDart graph s.val false)
local notation "pa" => initialSquareRawPairChart ML MR DL DR M C divides twoPower x coupons measured A placed s
local notation "colourAt" => initialSquareRawColour ML MR DL DR M C divides twoPower x coupons measured A placed s
local notation "embed" => D.presentation.field.complexEmbedding

end SymPlGH.Record
