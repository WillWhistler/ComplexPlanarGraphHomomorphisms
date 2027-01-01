module

public import SymPlGH.Problem.Fielded.FieldedInitialMixedTraceRows
public import SymPlGH.Problem.Fielded.FieldedInitialSquarePaidInput
public import SymPlGH.Problem.BlackFace.BlackFaceDeterministicRoster
public import SymPlGH.Complexity.Structured.FramedListRepeat

/-!
# Write the retained exterior and trace rows in the original owner order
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

local notation "order" => initialSquareBankComparisonOrder (run)
local notation "keys" => initialMixedSignedKindNumber period phasePeriod

abbrev FieldedInitialRetainedBands.OwnerRows (P : Presentation q q) := listBitEncoding (entrancePaidOwnerRowBits P)
open FieldedInitialRetainedBands

abbrev Input_fieldedInitialRetainedBands := FieldedNonzeroConnectedInput D.residuePalette
abbrev Row_fieldedInitialRetainedBands := EntrancePaidOwnerRow D.presentation
abbrev Rows_fieldedInitialRetainedBands := OwnerRows D.presentation
abbrev FieldedInitialRetainedBands.Inputs := fieldedNonzeroConnectedInputBits D.residuePalette
/-- Helper `N` of this file. -/
abbrev fieldedInitialRetainedBandsN := natBitEncoding
/-- Helper `Codes` of this file. -/
abbrev fieldedInitialRetainedBandsCodes := prodBitEncoding fieldedInitialRetainedBandsN fieldedInitialRetainedBandsN

variable (leftWriter rightWriter : Program (Input_fieldedInitialRetainedBands (D := D)) (List (Row_fieldedInitialRetainedBands (D := D))) (Inputs (D := D)) (Rows_fieldedInitialRetainedBands (D := D)))
  (reserved : Row_fieldedInitialRetainedBands (D := D))

local notation "countSquares" => (framedListLengthUnary (fieldedInitialRetainedBandsCodes)).comp
  (fieldedInitialMixedSignedByEdgeProgram D M.large divides twoPower (nativeSourceOne C.large))
local notation "traceBand" => fieldedInitialMixedTraceBandProgram ML MR DL DR M C divides twoPower

/-- The old square interval has the actual number of signed rows.
The separate square selector supplies each completed receipt at its
original owner index. -/
def fieldedInitialRetainedBandsProgram : Program (Input_fieldedInitialRetainedBands (D := D)) (List (Row_fieldedInitialRetainedBands (D := D))) (Inputs (D := D))
    (Rows_fieldedInitialRetainedBands (D := D)) := by
  let square := (repeatFramedListByUnary (entrancePaidOwnerRowBits D.presentation)).comp
    ((constant (Inputs (D := D)) (Rows_fieldedInitialRetainedBands (D := D)) [reserved]).fanout (countSquares))
  let append := appendFramedList (entrancePaidOwnerRowBits D.presentation)
  let front := append.comp (leftWriter.fanout rightWriter)
  let back := append.comp (square.fanout (traceBand))
  exact append.comp (front.fanout back)

variable (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

local notation "vertex" => checkerboardNativeCouponOrder (run)
local notation
    "placements" => fieldedInitialMixedEntranceLaneNames ML MR DL DR M C divides twoPower x coupons measured A placed
local notation
    "typed" => fieldedInitialMixedEntranceLaneNames_shore ML MR DL DR M C divides twoPower x coupons measured A placed
local notation "square" => initialSquareBankSquareOrder (run)
local notation "hosts" => initialSquareBankHostNumber (run)
local notation "K" => D.presentation.field.K
local notation "shared" => entranceSocketAddress ∘
  (mixedEntranceSquareBankRailNumber (placements) (hosts) (order).symm (square).symm) ∘ Sum.inl
local notation "input[" pay
    "]" => initialSquareBankQueryInput ML MR DL DR M C divides twoPower x coupons measured A placed old
  (vertex) (square) (order) (hosts) (placements) (keys) (typed) pay
local notation "outside" => (graph).val.leftVertices+(graph).val.rightVertices
local notation "oldPort" => MixedEntrancePort (G) (W)
local notation "names" => initialSquareBankRoster ML MR DL DR M C divides twoPower x coupons measured A placed old
  (vertex) (square) (order) (hosts) (placements) (typed)

/-- Before square insertion, an original owner still uses the exact
shared rail numbers of the prepared mixed entrance. -/
def initialRetainedOwnerRow (prior : V → K) (v : V) : Row_fieldedInitialRetainedBands (D := D) :=
  let C := old.old v
  ((C.templateOccurrence C.order ((shared) ∘ mixedEntranceSeam (G) (W) (.inl v)),prior v),(none,none))

local notation "read[" pay
    "]" => initialRetainedOwnerRow ML MR DL DR M C divides twoPower x coupons measured A placed old pay

end SymPlGH.Record
