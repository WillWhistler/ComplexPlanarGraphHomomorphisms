module

public import SymPlGH.Problem.Placed.PlacedInitialSignedSquare
public import SymPlGH.Problem.Mixed.MixedEntranceConnectorPlacement
public import SymPlGH.Problem.Entrance.EntranceVacuumCollar
public import SymPlGH.Problem.ExactRibbonChartExtension
public import SymPlGH.Problem.ClosedDiskSimultaneousCollars
public import SymPlGH.Problem.CompletedEntranceMeasuredRibbons
/-!
# Original square and comparison banks on the same entrance atlas

All bank sources occupy collars of their own measured owner discs.
One radius separates the enlarged discs and keeps every original
fine ribbon fixed.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization Set unitInterval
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

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "S" => PublicNegativeEdge graph (run).success
local notation "E" => (S × Bool)
local notation "Host" => (PublicBlackDart graph × Fin 2)
local notation "Site" => (V ⊕ (E ⊕ Host))
local notation "squareSite[" c "]" => (Sum.inl (Sum.inr (Sum.inl c)) : Site)
local notation "midSite[" c "]" => (Sum.inr (Sum.inl c) : Site)
local notation "chart[" c "]" => (A.vertex c).rayAligned.chart
local notation "outside" => fineRibbonDrawing A.strip A.strips (Width)

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))

/-- Each old original square and each signed comparison is
completed on its own prescribed plate, using the common radius. -/
structure InitialEntranceBankPlacements where
  square : ∀ s : S, PlacedInitialSignedSquare ML MR DL DR M C divides twoPower x s measured A
  row : ∀ e : E, NumberedRimCapMeasure (chart[midSite[e]]) (outgoingRibbonCap A.strip (midSite[e]))
  orientation : ∀ e, (row e).reverseCap = (A.row (midSite[e])).reverseCap
  radius : ℝ
  wide : 1 < radius
  disjointDiscs : Pairwise fun i j : Site => Disjoint
    (homeomorphicClosedDiskAtRadius (fun v => chart[v]) (fun _ => radius) i)
    (homeomorphicClosedDiskAtRadius (fun v => chart[v]) (fun _ => radius) j)
  comparison : ∀ e : E, PlacedComparisonOnOriginalStrips ((J) e) A.strip (.inl e) (row e) A.strips (Width) ((size) e)
  comparisonBanks : ∀ e : E, PlacedVacuumConnectors (comparison e) radius
  squareBanks : ∀ s : S, PlacedVacuumSources (square s).drawing (chart[squareSite[s]]) (square s).row.base
    (square s).gap radius (outside).support

end SymPlGH.Record
