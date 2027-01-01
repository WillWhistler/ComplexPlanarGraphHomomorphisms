module

public import SymPlGH.Problem.Fielded.FieldedInitialSquarePaidPrepare
public import SymPlGH.Problem.PreparedEntrancePaidOutput
public import SymPlGH.Problem.Initial.InitialOriginalQueryRecovery

/-!
# Read the original fielded value from the compiler’s paid output
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.Envelope
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical BigOperators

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
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "Exterior" => PublicExteriorSite graph
local notation "Trace" => CheckerboardNativeFace graph (run).seed
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "S" => PublicNegativeEdge graph (run).success
local notation "E" => (S × Bool)
local notation "Host" => (PublicBlackDart graph × Fin 2)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))

variable (placed : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured A coupons)

local notation
    "oldSide" => fun i : EntranceFineLane (W) => mixedEntranceRailShore A placed.row (W) (J) (size) (.inl (.inl i))
local notation "order" => initialSquareBankComparisonOrder (run)
local notation "keys" => initialMixedSignedKindNumber period phasePeriod

abbrev FieldedInitialOriginalPaidRead.OwnerRows (P : Presentation q q) := listBitEncoding (entrancePaidOwnerRowBits P)
open FieldedInitialOriginalPaidRead

variable (oldWriter : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (List (EntrancePaidOwnerRow D.presentation)) (fieldedNonzeroConnectedInputBits D.residuePalette)
        (OwnerRows D.presentation))
  (fallback : PaidEntranceReceipt D.presentation)

variable (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)
  (fallbackRow : PaidEntranceTemplate D.presentation) (unusedCoupon : CompletedEntranceCoupon D.presentation)

local notation "vertex" => checkerboardNativeCouponOrder (run)
local notation
    "placements" => fieldedInitialMixedEntranceLaneNames ML MR DL DR M C divides twoPower x coupons measured A placed
local notation
    "typed" => fieldedInitialMixedEntranceLaneNames_shore ML MR DL DR M C divides twoPower x coupons measured A placed
local notation "square" => initialSquareBankSquareOrder (run)
local notation "hosts" => initialSquareBankHostNumber (run)
local notation "K" => D.presentation.field.K
local notation "input[" pay
    "]" => initialSquareBankQueryInput ML MR DL DR M C divides twoPower x coupons measured A placed old
  (vertex) (square) (order) (hosts) (placements) (keys) (typed) pay
local notation "legal[" pay
    "]" => initialSquareBankLegalQueryInput ML MR DL DR M C divides twoPower x coupons measured A placed old
  (vertex) (square) (order) (hosts) (placements) (keys) fallbackRow unusedCoupon (typed) pay
local notation "writer" => squarePaidQueryWithVacuaProgram DL DR fallbackRow (roster) (keys) coupons unusedCoupon

end SymPlGH.Record
