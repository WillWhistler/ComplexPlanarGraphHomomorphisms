module

public import SymPlGH.Problem.Fielded.FieldedInitialTraceBand
public import SymPlGH.Problem.Initial.InitialMixedEntranceLaneWriter
public import SymPlGH.Problem.Initial.InitialMixedSourceOneAtlas
public import SymPlGH.Problem.Mixed.MixedEntranceRailNumbers

/-!
# The paid trace band of the actual numbered entrance

The original selected and unopened trace rows use the common signed
address prefix. Their repeated cap templates are read directly against
the same measured pieces used by the expanded square entrance.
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

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "Trace" => CheckerboardNativeFace graph (run).seed

variable (placed : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured A coupons)

local notation "order" => initialSquareBankComparisonOrder (run)

private abbrev N := natBitEncoding
/-- Helper `Keys` of this file. -/
abbrev fieldedInitialMixedTraceRowsKeys := listBitEncoding entranceHalfLaneKeyBits
abbrev FieldedInitialMixedTraceRows.Owners (P : Presentation q q) := listBitEncoding (entrancePaidOwnerRowBits P)
open FieldedInitialMixedTraceRows

local notation "cols" => fieldedInitialMixedEntranceLaneKeysProgram ML MR DL DR M C divides twoPower
local notation "base" => (lengthFramedList entranceHalfLaneKeyBits).comp ((projectFirst fieldedInitialMixedTraceRowsKeys fieldedInitialMixedTraceRowsKeys).comp (cols))
local notation "cap" => initialMixedTraceCap DR C
local notation "perVisit" => ((q : D.presentation.field.K)^2)
local notation "leftCount" => ((cols).run x).1.length
local notation
    "names" => fieldedInitialMixedEntranceLaneNames ML MR DL DR M C divides twoPower x coupons measured A placed
local notation "hosts" => initialSquareBankHostNumber (run)
local notation "shared" => entranceSocketAddress ∘
  (mixedEntranceSquareBankRailNumber (names) (hosts) (order).symm (initialSquareBankSquareOrder (run)).symm) ∘ Sum.inl

/-- Write the trace band on the same base address column as the numbered
signed entrance. The selected trace is followed by each original unopened trace. -/
def fieldedInitialMixedTraceBandProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (List (EntrancePaidOwnerRow D.presentation))
      (fieldedNonzeroConnectedInputBits D.residuePalette) (Owners D.presentation) :=
  fieldedInitialTraceBandProgram (cap) (perVisit) (base)

variable (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

local notation "piece[" f "]" => old.old (.inr (.inr f))
local notation "degree[" f "]" => checkerboardNativeFaceWidth (graph) (run).seed f
local notation "original[" f "]" => checkerboardNativeFaceSocketRow (graph) (run).success (run).seed f
local notation "pays[" f "]" => (perVisit)^degree[f]
local notation "row[" f "]" => ((piece[f].templateOccurrence piece[f].order
  ((shared) ∘ mixedEntranceSeam (G) (W) (.inl (.inr (.inr f)))),pays[f]),(none,none))

end SymPlGH.Record
