module

public import SymPlGH.Problem.Initial.InitialEntranceBankPlacements
public import SymPlGH.Problem.Initial.InitialMixedSignedByEdge
public import SymPlGH.Problem.Source.SourceOneHalfLaneRoster
public import SymPlGH.Problem.Initial.InitialSquareBankOriginalNumbers

/-!
# Write every old shared signed name from the original fielded input

The directed signed labels determine both old shore words. Their
filtered keys are the exact typed names of every old fine ribbon lane.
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

private theorem laneShore_castCounts {l r l' r' : ℕ} (left : l = l') (right : r = r') (a : Fin l ⊕ Fin r) :
    shoreSide ((finCongr left).sumCongr (finCongr right) a) = shoreSide a := by
  cases a <;> rfl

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

/-- Compute both directed old shore words of every original
comparison, in its original printed order. -/
def fieldedInitialMixedEntranceHalfLaneWordsProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (List (List Bool × List Bool))
      (fieldedNonzeroConnectedInputBits D.residuePalette) (listBitEncoding entranceHalfLaneShorePairBits) :=
  (sourceOneHalfLaneRosterProgram (roster) (keys)).comp
    (fieldedInitialMixedSignedByEdgeProgram D M.large divides twoPower (nativeSourceOne C.large))

/-- Compute the two compact old shared address lists without
taking any coordinate or ribbon draw data as input. -/
def fieldedInitialMixedEntranceLaneKeysProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (List EntranceHalfLaneKey × List EntranceHalfLaneKey)
      (fieldedNonzeroConnectedInputBits D.residuePalette) entranceHalfLaneKeysBits :=
  entranceHalfLaneKeysProgram.comp (fieldedInitialMixedEntranceHalfLaneWordsProgram ML MR DL DR M C divides twoPower)

local notation "columns" => (fieldedInitialMixedEntranceLaneKeysProgram ML MR DL DR M C divides twoPower).run x

/-- At the placed original comparisons these are exactly their
directed old shore words. Every comparison uses its original slot. -/
theorem fieldedInitialMixedEntranceHalfLaneWordsProgram_exact :
    (fieldedInitialMixedEntranceHalfLaneWordsProgram ML MR DL DR M C divides twoPower).run x =
      entranceHalfLaneWordRows (order) (oldSide) := by
  simp only [fieldedInitialMixedEntranceHalfLaneWordsProgram, Program.comp_run,
      fieldedInitialMixedSignedByEdgeProgram_exact]
  exact sourceOneHalfLaneRosterProgram_placed (roster) (keys) A placed.row (slot) (J)
    (initialSquareBankSquareOrder (run)) placed.orientation

/-- Write the exact two old shore columns of the same measured layout. -/
theorem fieldedInitialMixedEntranceLaneKeysProgram_exact :
    (columns) = entranceHalfLaneKeysProgram.run (entranceHalfLaneWordRows (order) (oldSide)) := by
  rw [fieldedInitialMixedEntranceLaneKeysProgram,Program.comp_run,
    fieldedInitialMixedEntranceHalfLaneWordsProgram_exact ML MR DL DR M C divides twoPower x coupons measured A placed]

attribute [local irreducible] fieldedInitialMixedEntranceLaneKeysProgram fieldedInitialMixedEntranceHalfLaneWordsProgram
  entranceHalfLaneKeys entranceHalfLaneWordRows

/-- Helper `initial_mixed_entrance_lane_column_sizes` of this file. -/
theorem initial_mixed_entrance_lane_column_sizes :
    (columns).1.length = (entranceHalfLaneKeys (entranceHalfLaneWordRows (order) (oldSide)) false).length ∧
    (columns).2.length = (entranceHalfLaneKeys (entranceHalfLaneWordRows (order) (oldSide)) true).length := by
  let shape := entranceHalfLaneWordRows (order) (oldSide)
  have equal : (columns) = (entranceHalfLaneKeys shape false,entranceHalfLaneKeys shape true) :=
    (fieldedInitialMixedEntranceLaneKeysProgram_exact ML MR DL DR M C divides twoPower x coupons measured A
        placed).trans
      (entranceHalfLaneKeysProgram_run shape)
  exact ⟨congrArg (fun pair : List EntranceHalfLaneKey × List EntranceHalfLaneKey => pair.1.length) equal,
    congrArg (fun pair : List EntranceHalfLaneKey × List EntranceHalfLaneKey => pair.2.length) equal⟩

local notation
    "counts" => initial_mixed_entrance_lane_column_sizes ML MR DL DR M C divides twoPower x coupons measured A placed

/-- The sizes and numbers of old live signed lanes are the sizes
and positions of the computed columns. -/
def fieldedInitialMixedEntranceLaneNames :
    EntranceFineLane (W) ≃ Fin (columns).1.length ⊕ Fin (columns).2.length :=
  (entranceHalfLaneNumbering (order) (oldSide)).trans
    ((finCongr (counts).1.symm).sumCongr (finCongr (counts).2.symm))

local notation
    "numbering" => fieldedInitialMixedEntranceLaneNames ML MR DL DR M C divides twoPower x coupons measured A placed

/-- Each lane name is on the lane's old side. -/
theorem fieldedInitialMixedEntranceLaneNames_shore (lane : EntranceFineLane (W)) :
    shoreSide ((numbering) lane) = (oldSide) lane := by
  have read := entranceHalfLaneNumbering_shore (order) (oldSide) lane
  change shoreSide (((finCongr (counts).1.symm).sumCongr (finCongr (counts).2.symm))
    (entranceHalfLaneNumbering (order) (oldSide) lane)) = _
  exact (laneShore_castCounts (counts).1.symm (counts).2.symm
    (entranceHalfLaneNumbering (order) (oldSide) lane)).trans read

end SymPlGH.Record
