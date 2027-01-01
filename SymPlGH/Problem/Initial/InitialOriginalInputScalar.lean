module

public import SymPlGH.Problem.Initial.InitialOriginalTraceContraction
public import SymPlGH.Problem.Initial.InitialOriginalSquareContraction
public import SymPlGH.Problem.Checkerboard.CheckerboardSignedScale
public import SymPlGH.Problem.Initial.InitialLeftOriginalWeights
public import SymPlGH.Problem.Initial.InitialOriginalValueAtSinks

/-!
# The source-one entrance recovers the original marked graph value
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

open SymPlGH.Envelope

local notation "Input" => x.val.val.val.val
local notation "embed" => D.presentation.field.complexEmbedding
private def originalLeftFieldPhase (a : Fin q) : K :=
  fieldReaderPhase MR.control.conjugate (rightPowerConjugateRows (P := D.transpose.presentation)
    MR.control.conjugate 2) q a

local notation "leftPhase" => originalLeftFieldPhase MR
local notation "rightPhase" => fieldReaderPhase DR.control.conjugate
  (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) q
local notation "widths" => ((M.fine.width : K) * (C.fine.width : K))
local notation "negative" => computedPublicNegativeEdge graph (run).success
local notation "Edge" => Fin (graph).val.edges.length
local notation "Face" => CheckerboardNativeFace graph (run).seed
local notation "Width" => checkerboardNativeFaceWidth graph (run).seed
local notation "Dart" => PublicBlackDart graph
local notation "contour" => checkerboardNativeTraceCorners graph (run).success (run).seed

omit [Nonempty (Fin q)] in
private def splitColours : (Site → Fin q) ≃ PublicBlockAssignment graph q q where
  toFun colors := (fun v => colors (.inl v),fun v => colors (.inr v))
  invFun colors := Sum.elim colors.1 colors.2
  left_inv colors := by funext v; cases v <;> rfl
  right_inv _ := rfl

variable (σ : PublicExteriorSite x.val.val.val.val.graph → Fin q)

local notation "bip" => (splitColours x) σ
local notation "coefficient" => initialOriginalExteriorCoefficient MR DR M C divides twoPower x
local notation "moment" => checkerboardPublicMoment (Input) (fun a => ((leftPhase) a)⁻¹)
  (fun b => ((rightPhase) b)⁻¹) (bip)
local notation "column" => initialOriginalWireColumn ML MR DL DR M C divides twoPower x σ
local notation "sink" => initialOriginalSinkWeight ML MR DL DR M C divides twoPower x coupons measured A placed
local notation
    "squareTable" => (fun a b => (widths) * (D.presentation.block a b ^ 2 * ((leftPhase) a * (rightPhase) b)))
local notation "dual" => (fun a b => (q : K)⁻¹ * (D.presentation.block a b)⁻¹)
local notation "overlap" => checkerboardDartOverlap (Input) D.presentation.block (dual) (bip)

private def receivedAt (v : V) : ℂ :=
  ∑ pin : (e : Inlet[v]) → (Raw) e.val, (∏ e : Inlet[v], (column) e.val (pin e)) * (sink) v pin

local notation "readAt" => receivedAt ML MR DL DR M C divides twoPower x coupons measured A placed σ

local notation "traceFactor" => fun e : Edge =>
  checkerboardEdgeOverlap (Input) (run).success D.presentation.block (dual) (bip) e

/-- Class weights and dual hosts contribute one fixed factor per
negative original occurrence. -/
def initialOriginalSourceScale : K := (widths) * (q : K)⁻¹

end SymPlGH.Record
