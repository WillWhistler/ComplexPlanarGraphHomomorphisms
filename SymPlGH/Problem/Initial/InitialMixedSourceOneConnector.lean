module

public import SymPlGH.Problem.Initial.InitialMixedSourceOneAtlas
public import SymPlGH.Problem.Mixed.MixedEntranceConnectorPlacement
public import SymPlGH.Problem.Mixed.MixedEntranceOldSeamCurrents

/-!
# A common connector drawing for the complete initial paid network

The two vacuum sources of each signed comparison occupy its
measured bank collars. The physical hosts directly join their
original exterior and black trace sites.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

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

abbrev InitialMixedSourceOneConnector.initialEdges {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success ×
      Bool
open InitialMixedSourceOneConnector

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "E" => initialEdges D x
local notation "HostIds" => PublicBlackDart graph × Fin 2
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "before[" e "]" => (roster).encoding ((slot) e)
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := (HostIds)) (W)
local notation "hostCharge" => fun (h : HostIds) => if h.2 = 0 then (1 : D.residuePalette.PortCurrent) else -1

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)
  (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))
local notation "Rows" => ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
  (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e)))

variable (row : ∀ e : initialEdges D x, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
  (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))

variable (sites : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A row)

local notation "N" => mixedEntranceGraph A row (W) (J) (size) sites.old
local notation "ends" => mixedEntranceEnds (G) (W)
local notation "balanced" rail => D.residuePalette.CurrentNeutral ((N).side rail)
  ((N).endCurrent (ends) D.residuePalette rail false + (N).endCurrent (ends) D.residuePalette rail true)

/-- The selected paid old family and every signed midpoint use
one physical alignment, with all actual signed and host seams
neutral in the residue palette. -/
theorem initialMixedOriginalSites_connector
    (orientation : ∀ e, (row e).reverseCap = (A.row (.inr (.inl e))).reverseCap)
    (placed : ∀ e : E, PlacedComparisonOnOriginalStrips ((J) e) A.strip (.inl e) (row e) A.strips (Width) ((size) e))
    {radius : ℝ} (banks : ∀ e : E, PlacedVacuumConnectors (placed e) radius) (wide : 1 < radius)
    (apart : Pairwise fun i j : V ⊕ (E ⊕ HostIds) => Disjoint
      (homeomorphicClosedDiskAtRadius (fun v => (A.vertex v).rayAligned.chart) (fun _ => radius) i)
      (homeomorphicClosedDiskAtRadius (fun v => (A.vertex v).rayAligned.chart) (fun _ => radius) j)) :
    Nonempty ((N).ConnectorPlacement (ends)) ∧
      ((∀ lane : EntranceFineLane (W), balanced (.inl (.inl lane))) ∧
        ∀ h : HostIds, balanced (.inr h)) := by
  refine ⟨⟨mixedEntranceConnectorPlacement A row (W) (J) (size) sites.old sites.drawing placed banks wide apart
    sites.inside sites.point⟩, ?_⟩
  constructor
  · rintro ⟨⟨e,b⟩,i⟩
    cases b
    · exact mixedEntranceSignedSource_currentNeutral A row (roster) (slot) (slot) (fun _ => rfl)
        (J) sites.old e (orientation e) i (sites.source_current e i)
    · exact mixedEntranceSignedTarget_currentNeutral A row (roster) (slot) (slot) (fun _ => rfl)
        (J) sites.old e (orientation e) i (sites.target_current e i)
  · intro h
    exact mixedEntranceHost_currentNeutral A row (roster) (slot) (slot) (fun _ => rfl) (J)
      sites.old h ((hostCharge) h) (sites.hostSource h) (sites.hostTarget h)

end SymPlGH.Record
