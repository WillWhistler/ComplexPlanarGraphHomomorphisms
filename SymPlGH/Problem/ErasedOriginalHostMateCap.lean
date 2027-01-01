module

public import SymPlGH.Problem.Initial.InitialMixedSourceOneAtlas
public import SymPlGH.Problem.Initial.InitialOriginalWireColumns

/-!
# Close an erased original host leaf at its own marked source ports
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers NativeOrderedRailPiece
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.NativeRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization Set unitInterval
open PlanarCounting.Statement (toPlanarHomGraph)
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

local notation "Field" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Cap" => initialMixedTraceCap DR C
local notation "Site" => PublicExteriorSite graph

local notation "Ext" => PublicExteriorSite graph
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)
  (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)
  (row : ∀ e : PublicNegativeEdge x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool,
    NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
      (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A row)

end SymPlGH.Record
