module

public import SymPlGH.Problem.Initial.InitialSquareReceipt
public import SymPlGH.Problem.Entrance.EntranceSquarePaidQuery
public import SymPlGH.Problem.Placed.PlacedInitialSquarePiece
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Select the actual placed square receipt by its two carry numbers

Keep the measured original site and outer sockets while the fixed
table supplies the owner's graph, payment and two bank numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted NativeSourceOneRoster NativeRailPiece
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData SymPlGH.TwoSorted.RightCarryLabel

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
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (divides : phasePeriod ∣ period)
  (fallback : PaidEntranceReceipt D.presentation)

/-- Measured old owner address, selected original square label pair,
and the old output sockets in their measured order. -/
abbrev InitialSquareQuerySelection := ℕ × ((ℕ × ℕ) × List TemplateSocket)

abbrev N_initialSquareQuerySelections := natBitEncoding
abbrev Key_initialSquareQuerySelections := prodBitEncoding N_initialSquareQuerySelections N_initialSquareQuerySelections
abbrev InitialSquareQuerySelections.Names := listBitEncoding templateSocketBits
open InitialSquareQuerySelections
abbrev AtSite := prodBitEncoding N_initialSquareQuerySelections Names

/-- The bit encoding of `InitialSquareQuerySelection`. -/
abbrev initialSquareQuerySelectionBits : BitEncoding InitialSquareQuerySelection :=
  prodBitEncoding N_initialSquareQuerySelections (prodBitEncoding Key_initialSquareQuerySelections Names)

local notation "Receipt" => initialSquareReceiptBits D.presentation
local notation "Selected" => entranceOriginalSquareSelectionBits D.presentation
local notation "Pick" => initialSquareReceiptProgram ML MR DL DR M C divides

attribute [local irreducible] initialSquareReceiptProgram

/-- Resolve each selected carry pair on the original counted site. -/
def initialSquareQuerySelectionProgram :
    Program InitialSquareQuerySelection (Option (EntranceOriginalSquareSelection D.presentation))
      initialSquareQuerySelectionBits (optionBitEncoding Selected) := by
  let site := projectFirst N_initialSquareQuerySelections (prodBitEncoding Key_initialSquareQuerySelections Names)
  let more := projectSecond N_initialSquareQuerySelections (prodBitEncoding Key_initialSquareQuerySelections Names)
  let key := (projectFirst Key_initialSquareQuerySelections Names).comp more
  let ports := (projectSecond Key_initialSquareQuerySelections Names).comp more
  let attach := projectFirst Receipt AtSite
  let keep := projectSecond Receipt AtSite
  let combine := ((projectFirst N_initialSquareQuerySelections Names).comp keep).fanout (attach.fanout ((projectSecond N_initialSquareQuerySelections Names).comp keep))
  let result := (mapOptionWithRetained combine fallback).comp ((Pick).comp key |>.fanout (site.fanout ports))
  exact (mapOptionProgram (projectSecond Receipt Selected) (fallback,(0,fallback,[]))).comp result

/-- Resolve the original square selections in their measured order.
Every entry must carry valid source-one labels. -/
def initialSquareQuerySelectionsProgram :
    Program (List InitialSquareQuerySelection) (Option (List (EntranceOriginalSquareSelection D.presentation)))
      (listBitEncoding initialSquareQuerySelectionBits) (optionBitEncoding (listBitEncoding Selected)) := by
  let choices := mapFramedList (initialSquareQuerySelectionProgram ML MR DL DR M C divides fallback)
  let rows := listBitEncoding Selected
  let all := allBoolFramedListProgram.comp (mapFramedList (optionIsSome Selected))
  let selected := (optionSome rows).comp (compactOptionFramedList Selected (0,fallback,[]))
  let absent := constant (listBitEncoding (optionBitEncoding Selected)) (optionBitEncoding rows) none
  exact ((selectByBool (optionBitEncoding rows)).comp (all.fanout (selected.fanout absent))).comp choices

section Placed

set_option quotPrecheck false

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open SymPlGH.Source SymPlGH.Bridge.RotationWheel

variable (twoPower : ∃ a : ℕ, phasePeriod = 2^a) (x : FieldedNonzeroConnectedInput D.residuePalette)
  (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "graph" => x.val.val.val.val.graph
local notation "clockZero" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "Square" => PublicNegativeEdge graph (clockZero).success
local notation "Vertices" => CheckerboardNativeCoupon graph (clockZero).success (clockZero).seed
local notation "Rail" => checkerboardNativeRailSkeleton graph (clockZero).success (clockZero).seed
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "width" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Wide" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (width)
local notation "Old[" e "]" => EntranceSitePort (Rail) (Wide) (.inl (.inr (.inl e)))
local notation "Placed[" e "]" => PlacedInitialSignedSquare ML MR DL DR M C divides twoPower x e measured A

end Placed

end SymPlGH.Record
