module

public import SymPlGH.Problem.Initial.InitialSquareMixedTransport
public import SymPlGH.Problem.Initial.InitialTraceMixedTransport
public import SymPlGH.Problem.Initial.InitialLeftMixedTransport
public import SymPlGH.Problem.Initial.InitialRightPlacedTransport

/-!
# The original coupon family before the source-one encoding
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

/-- Each unencoded coupon uses its actual original occurrences.
The two exterior decoders carry the marked moments, the signed
square carries the two occupied cuts, and the trace keeps its
physical matrix-unit order. -/
def initialSquareBankOriginalCoupons : ∀ v : V, EntranceCoupon (G).src (G).dst Raw v
  | .inl (.inl v) => Matrix.of fun out _ =>
    originalLeftMixedSourceValue ML MR DL DR M C divides twoPower x v out
  | .inl (.inr v) => Matrix.of fun out _ =>
    OriginalRightSiteDecoder.originalRightMixedSourceValue
        (initialMixedRightCutRead ML MR DL DR M C divides twoPower x v) out
  | .inr (.inl s) => Matrix.of fun _ pins =>
    initialSquareOriginalValue ML MR DL DR M C divides twoPower x coupons measured A placed s pins
  | .inr (.inr f) => Matrix.of fun _ pins =>
    initialTraceOriginalValue ML MR DL DR M C divides twoPower x f pins

local notation
    "Coupons" => initialSquareBankOriginalCoupons ML MR DL DR M C divides twoPower x coupons measured A placed

/-- Keep the two chosen exterior units and the trace's literal
payment, including at a vertex whose local coefficient vanishes. -/
def initialOriginalVertexPayment
    (left : Fin (graph).val.leftVertices → Kˣ) (right : Fin (graph).val.rightVertices → Kˣ) : V → Kˣ := by
  have _ : CharZero K := Algebra.charZero_of_charZero ℚ K
  have live : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance))
  exact fun v => match v with
    | .inl (.inl v) => left v
    | .inl (.inr v) => right v
    | .inr (.inl _) => 1
    | .inr (.inr f) => Units.mk0 (((q : K)^2) ^ (checkerboardNativeFaceWidth graph (run).seed f))
        (pow_ne_zero _ (pow_ne_zero 2 live))

local notation "pay[" a "," b "]" => initialOriginalVertexPayment (D := D) x a b

end SymPlGH.Record
