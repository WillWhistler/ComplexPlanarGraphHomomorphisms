module

public import SymPlGH.Problem.Initial.InitialMixedEntranceComparisonPicks
public import SymPlGH.Problem.Initial.InitialSquarePrintedSelections
public import SymPlGH.Problem.Placed.PlacedInitialSquarePrintedOldWords

/-!
# Select the original paid square receipts from the fielded input

The original exterior counts, paired signed slot labels and target
socket words determine each selected square at its own numbered site.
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

abbrev N_fieldedInitialSquareSelections := natBitEncoding
abbrev FieldedInitialSquareSelections.Roots (P : Presentation q q) := listBitEncoding (checkerboardInitialRootBits P)
open FieldedInitialSquareSelections

def fieldedInitialExteriorCountProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) ℕ
      (fieldedNonzeroConnectedInputBits D.residuePalette) N_fieldedInitialSquareSelections := by
  let initial := fieldedCheckerboardInitialRosterProgram D.residuePalette
  let row := (projectSecond fieldedCheckerboardInitialRowsBits
      (checkerboardInitialRosterBits D.presentation)).comp initial
  let roots := (projectFirst (prodBitEncoding (Roots D.presentation) (Roots D.presentation)) _).comp row
  let cardinality := lengthFramedList (checkerboardInitialRootBits D.presentation)
  let left := cardinality.comp ((projectFirst (Roots D.presentation) (Roots D.presentation)).comp roots)
  let right := cardinality.comp ((projectSecond (Roots D.presentation) (Roots D.presentation)).comp roots)
  exact add.comp (left.fanout right)

/-- The original square requests are produced from the original
fielded word alone, before fixed receipt selection. -/
def fieldedInitialSquareRawSelectionsProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (List InitialSquareQuerySelection)
      (fieldedNonzeroConnectedInputBits D.residuePalette) (listBitEncoding initialSquareQuerySelectionBits) :=
  let exterior := fieldedInitialExteriorCountProgram (D := D)
  let sockets := fieldedInitialMixedEntranceSocketRowsProgram ML MR DL DR M C divides twoPower
  let slots := fieldedInitialMixedSignedByEdgeProgram D M.large divides twoPower (nativeSourceOne C.large)
  (initialSquarePrintedSelectionsProgram (Fintype.card (RightCarryLabel period phasePeriod))).comp
    ((exterior.fanout sockets).fanout slots)

/-- Resolve all original square owner and source rows against the finite
paid catalogue, retaining every old owner address. -/
def fieldedInitialSquareSelectionsProgram (fallback : PaidEntranceReceipt D.presentation) :
    Program (FieldedNonzeroConnectedInput D.residuePalette)
        (Option (List (EntranceOriginalSquareSelection D.presentation)))
      (fieldedNonzeroConnectedInputBits D.residuePalette)
      (optionBitEncoding (listBitEncoding (entranceOriginalSquareSelectionBits D.presentation))) :=
  (initialSquareQuerySelectionsProgram ML MR DL DR M C divides fallback).comp
    (fieldedInitialSquareRawSelectionsProgram ML MR DL DR M C divides twoPower)

local notation
    "names" => fieldedInitialMixedEntranceLaneNames ML MR DL DR M C divides twoPower x coupons measured A placed
local notation "squares" => initialSquareBankSquareOrder (run)
local notation "outsideCount" => (graph).val.leftVertices+(graph).val.rightVertices

local notation "Old[" s "]" => EntranceSitePort (G) (Width) (.inl (.inr (.inl s)))

end SymPlGH.Record
