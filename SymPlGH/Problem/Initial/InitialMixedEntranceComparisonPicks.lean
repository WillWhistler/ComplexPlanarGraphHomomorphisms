module

public import SymPlGH.Problem.Initial.InitialMixedEntranceLaneWriter
public import SymPlGH.Problem.Entrance.EntranceSelfComparisonPicks
public import SymPlGH.Problem.Mixed.MixedEntranceTemplateRead
public import SymPlGH.Problem.Entrance.EntranceOriginalComparisonSelection
/-!
# Compute the exact original comparison inputs

The clock-zero numerical writer supplies both half-words and the fixed
comparison label at every original signed ribbon. The emitted ports
are read on the measured atlas in its literal outgoing order.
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

private abbrev N := natBitEncoding
private abbrev Slots := listBitEncoding N
abbrev SocketRows_initialMixedEntranceComparisonPicks := listBitEncoding entranceHalfLaneSocketPairBits

/-- The two old forward socket words at each original comparison. -/
def fieldedInitialMixedEntranceSocketRowsProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (List (List TemplateSocket × List TemplateSocket))
      (fieldedNonzeroConnectedInputBits D.residuePalette) SocketRows_initialMixedEntranceComparisonPicks :=
  let words := fieldedInitialMixedEntranceHalfLaneWordsProgram ML MR DL DR M C divides twoPower
  let columns := entranceHalfLaneKeysProgram.comp words
  entranceHalfLaneSocketRowsProgram.comp (columns.fanout words)

local notation
    "names" => fieldedInitialMixedEntranceLaneNames ML MR DL DR M C divides twoPower x coupons measured A placed

/-- Compute the selected self-comparison template inputs from the
actual signed labels and the two original directed half-words. -/
def fieldedInitialMixedEntranceComparisonPicksProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (List EntranceComparisonSelection)
      (fieldedNonzeroConnectedInputBits D.residuePalette) (listBitEncoding entranceComparisonSelectionBits) :=
  let original := fieldedInitialMixedSignedByEdgeProgram D M.large divides twoPower (nativeSourceOne C.large)
  let signed := entranceDirectedSlotNumeralsProgram.comp original
  entranceSelfComparisonPicksProgram.comp (signed.fanout
    (fieldedInitialMixedEntranceSocketRowsProgram ML MR DL DR M C divides twoPower))

local notation "chart[" e "]" => (.inr ⟨((slot) e,(slot) e),rfl⟩ : EntranceLabel count
    (id : (RightCarryLabel period phasePeriod ⊕ RightCarryLabel period phasePeriod) → _))

end SymPlGH.Record
