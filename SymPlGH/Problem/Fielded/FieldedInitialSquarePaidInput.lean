module

public import SymPlGH.Problem.Fielded.FieldedInitialSquareSelections
public import SymPlGH.Problem.Initial.InitialMixedEntranceBaseCounts
public import SymPlGH.Problem.Initial.InitialSquareBankPaidQueryRead

/-!
# Assemble the clock-zero paid input from its original bands

The comparison selections, square receipts and shared header are
computed from the public input. The retained original coupon band
uses the same old names to form the single paid query input.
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

abbrev U_fieldedInitialSquarePaidInput := unaryNatBitEncoding
abbrev Counts_fieldedInitialSquarePaidInput := prodBitEncoding U_fieldedInitialSquarePaidInput U_fieldedInitialSquarePaidInput
abbrev FieldedInitialSquarePaidInput.Choices := listBitEncoding entranceComparisonSelectionBits
open FieldedInitialSquarePaidInput
abbrev Cmp := prodBitEncoding Counts_fieldedInitialSquarePaidInput Choices
abbrev SquareRows (P : Presentation q q) := listBitEncoding (entranceOriginalSquareSelectionBits P)
abbrev FieldedInitialSquarePaidInput.OwnerRows (P : Presentation q q) := listBitEncoding (entrancePaidOwnerRowBits P)
abbrev Existing (P : Presentation q q) := prodBitEncoding (OwnerRows P) Cmp

local notation "InputBits" => fieldedNonzeroConnectedInputBits D.residuePalette

def assembleInitialPaidInput (P : Presentation q q) :
    Program (List (EntranceOriginalSquareSelection P) × (List (EntrancePaidOwnerRow P) ×
      ((ℕ × ℕ) × List EntranceComparisonSelection))) (EntranceSquarePaidQueryInput P)
      (prodBitEncoding (SquareRows P) (Existing P)) (entranceSquarePaidQueryInputBits P) := by
  let squares := projectFirst (SquareRows P) (Existing P)
  let existing := projectSecond (SquareRows P) (Existing P)
  let old := (projectFirst (OwnerRows P) Cmp).comp existing
  let comparisons := (projectSecond (OwnerRows P) Cmp).comp existing
  exact (old.fanout squares).fanout comparisons

variable (oldWriter : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (List (EntrancePaidOwnerRow D.presentation)) (fieldedNonzeroConnectedInputBits D.residuePalette)
        (OwnerRows D.presentation))
  (fallback : PaidEntranceReceipt D.presentation)

/-- Join the costed original owner band to the counted header,
fixed square selections and all original comparison rows. -/
def fieldedInitialSquarePaidInputProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (Option (EntranceSquarePaidQueryInput D.presentation))
      InputBits (optionBitEncoding (entranceSquarePaidQueryInputBits D.presentation)) := by
  let squares := fieldedInitialSquareSelectionsProgram ML MR DL DR M C divides twoPower fallback
  let counts := fieldedInitialMixedEntranceBaseCountsProgram ML MR DL DR M C divides twoPower
  let picks := fieldedInitialMixedEntranceComparisonPicksProgram ML MR DL DR M C divides twoPower
  let rows := oldWriter.fanout (counts.fanout picks)
  let paid := entranceSquarePaidQueryInputBits D.presentation
  let attach := (mapOptionWithRetained (assembleInitialPaidInput D.presentation) []).comp (squares.fanout rows)
  exact (mapOptionProgram (projectSecond (SquareRows D.presentation) paid) ([],(([],[]),((0,0),[])))) |>.comp attach

variable (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)
  {nv : ℕ} (vertex : Fin nv ≃ CheckerboardNativeCoupon x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.seed)

local notation
    "placements" => fieldedInitialMixedEntranceLaneNames ML MR DL DR M C divides twoPower x coupons measured A placed
local notation
    "typed" => fieldedInitialMixedEntranceLaneNames_shore ML MR DL DR M C divides twoPower x coupons measured A placed
local notation "square" => initialSquareBankSquareOrder (run)
local notation "hosts" => initialSquareBankHostNumber (run)
local notation "input[" pay
    "]" => initialSquareBankQueryInput ML MR DL DR M C divides twoPower x coupons measured A placed old
  vertex (square) (order) (hosts) (placements) (keys) (typed) pay

end SymPlGH.Record
