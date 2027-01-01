module

public import SymPlGH.Problem.Fielded.FieldedInitialRetainedPaidRead
public import SymPlGH.Problem.UniformEntrancePaidWriter
public import SymPlGH.Problem.Initial.InitialLiveFoldedReplayFit

/-!
# The uniform paid entrance on the original certified rows
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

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

variable (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "E" => (PublicNegativeEdge graph (run).success × Bool)
local notation "S" => PublicNegativeEdge graph (run).success
local notation "Trace" => CheckerboardNativeFace graph (run).seed
local notation "K" => D.presentation.field.K

private abbrev Input (D : FramedProductData P R) := FieldedNonzeroConnectedInput D.residuePalette
private abbrev Bits (D : FramedProductData P R) := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev Marks_uniformFieldedInitialEntrance := listBitEncoding foldedOwnerVacuumRowBits

variable (leftWriter rightWriter : Program (FieldedNonzeroConnectedInput D.residuePalette)
  (List (EntrancePaidOwnerRow D.presentation)) (fieldedNonzeroConnectedInputBits D.residuePalette)
  (listBitEncoding (entrancePaidOwnerRowBits D.presentation)))

set_option maxRecDepth 2450 in
/-- The local programs' two rows are compared on one original
measured atlas, at the exact units used by its scalar read. -/
structure InitialRetainedBandWitness where
  measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x)
  atlas : ExactRibbonAtlas measured.drawing.subdivide
  banks : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured atlas coupons
  sites : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured atlas banks.row
  prior : V → Kˣ
  comparison : InitialSquareBankChartComparison ML MR DL DR M C divides twoPower x coupons measured atlas banks sites
    (initialSquareBankOriginalCoupons ML MR DL DR M C divides twoPower x coupons measured atlas banks)
    (fun v => (prior v : K))
  leftRead : leftWriter.run x = List.ofFn (fun v =>
    initialRetainedOwnerRow ML MR DL DR M C divides twoPower x coupons measured atlas banks sites
      (fun c => (prior c : K)) (.inl (.inl v)))
  rightRead : rightWriter.run x = List.ofFn (fun v =>
    initialRetainedOwnerRow ML MR DL DR M C divides twoPower x coupons measured atlas banks sites
      (fun c => (prior c : K)) (.inl (.inr v)))
  tracePayment : ∀ f : Trace, (prior (.inr (.inr f)) : K) =
    ((q : K)^2)^checkerboardNativeFaceWidth graph (run).seed f

local notation "Witness" => InitialRetainedBandWitness ML MR DL DR M C divides twoPower x coupons leftWriter rightWriter

/-- The report of the initial paid entrance: the entrance query input together with the certified
    rows. -/
abbrev InitialPaidEntranceReport (D : FramedProductData P R) :=
  EntranceSquarePaidQueryInput D.presentation ×
    ((ResidueInput D.residuePalette × D.presentation.field.K) × List FoldedOwnerVacuumRow)

/-- The bit encoding of `InitialPaidEntranceReport D`. -/
abbrev initialPaidEntranceReportBits (D : FramedProductData P R) : BitEncoding (InitialPaidEntranceReport D) :=
  prodBitEncoding (entranceSquarePaidQueryInputBits D.presentation)
    (prodBitEncoding (prodBitEncoding (residueInputBits D.residuePalette) (paidEntranceFieldBits D.presentation)) Marks_uniformFieldedInitialEntrance)

local notation "coefficient" => entranceCoefficientNumber (checkerboardNativeCouponOrder (run))
  (initialSquareBankComparisonOrder (run))
local notation "number" => entranceWithSquareBankSiteNumber (checkerboardNativeCouponOrder (run))
  (initialSquareBankSquareOrder (run)) (initialSquareBankComparisonOrder (run))
local notation "land" => fun site : V ⊕ E =>
  (Sum.inl (entranceCoefficientSite site) : EntrancePaidSite V E ⊕ (S × Bool))

set_option maxRecDepth 2300 in
/-- The paid report recovers the original value, counts its physical
sites and names the same occupied rows in both directories. -/
def InitialPaidEntranceReport.ReadsAt (out : InitialPaidEntranceReport D) (placed : Witness) : Prop :=
  let reported := out.2
  let compact := (emittedSquareCoefficientRowsProgram D.presentation).run (out.1,reported.2)
  let row := initialOriginalCoefficientOwnerRow ML MR DL DR M C divides twoPower x coupons
    placed.measured placed.atlas placed.banks
  reported.2.length = out.1.1.1.length + out.1.1.2.length * 2 + out.1.2.2.length * 3 ∧
  (fieldedOriginalEntranceDecodeProgram D (initialOriginalSourceScale MR DR M C)).run
    (x,reported.1.2,residueValue D.residuePalette reported.1.1) = fieldedValue D.presentation x.val.val.val.val ∧
  (∀ saved ∈ reported.2, ∀ pair, some pair = saved.1 ∨ some pair = saved.2 →
    pair.1 < reported.2.length ∧ pair.2 < max (Nat.card DR.Label) (Nat.card DL.Label)) ∧
  (∀ site : V ⊕ E, compact[((coefficient) site).val]? = some (row site) ∧
    reported.2[((number).symm (entranceSitesWithSquareBanks ((land) site))).val]? = some (row site)) ∧
  residueValue D.residuePalette reported.1.1 =
    (initialSquareBankEntranceGraph ML MR DL DR M C divides twoPower x coupons placed.measured placed.atlas
      placed.banks placed.sites).tensorContraction ∧
  reported.1.2 = ∏ c, initialSquareBankExpandedPayment ML MR DL DR M C divides twoPower x
    coupons placed.measured placed.atlas placed.banks (fun v => (placed.prior v : K)) c

/-- A report reads correctly when it does so for some witness. -/
def InitialPaidEntranceReport.Reads (out : InitialPaidEntranceReport D) : Prop :=
  ∃ known : Witness,
    InitialPaidEntranceReport.ReadsAt ML MR DL DR M C divides twoPower x coupons leftWriter rightWriter out known

variable (reserved : EntrancePaidOwnerRow D.presentation) (fallbackReceipt : PaidEntranceReceipt D.presentation)
    (fallbackRow : PaidEntranceTemplate D.presentation) (fallbackCoupon : CompletedEntranceCoupon D.presentation)

local notation "keys" => initialMixedSignedKindNumber period phasePeriod
local notation
    "oldWriter" => fieldedInitialRetainedBandsProgram ML MR DL DR M C divides twoPower leftWriter rightWriter reserved
local notation
    "compile" => fieldedInitialSquarePaidInputProgram ML MR DL DR M C divides twoPower (oldWriter) fallbackReceipt
local notation "At[" y
    "]" => InitialPaidEntranceReport.Reads ML MR DL DR M C divides twoPower y coupons leftWriter rightWriter

local notation "squareOrder" => initialSquareBankSquareOrder (run)
local notation "comparisonOrder" => initialSquareBankComparisonOrder (run)
local notation "hostOrder" => initialSquareBankHostNumber (run)

end SymPlGH.Record
