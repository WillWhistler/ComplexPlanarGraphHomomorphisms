module

public import SymPlGH.Problem.Initial.InitialSquareBankPrepared
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterContraction

/-!
# Emit the measured expanded entrance as one exact base-palette query

The legal graph, its scalar multiplier and the occupied owner directory
read the same printed site and rail names.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece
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
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

local notation "original" => mixedEntrancePieces A placed.row (W) (J) (size) old.old
local notation "oldPort" => MixedEntrancePort (G) (W)
local notation "oldEnds" => mixedEntranceEnds (G) (W)
local notation "oldSide" => mixedEntranceRailShore A placed.row (W) (J) (size)
local notation "Site" => (EntrancePaidSite V E ⊕ (S × Bool))

local notation
    "physicalPieces" => initialSquareBankEntrancePieces ML MR DL DR M C divides twoPower x coupons measured A placed old

variable {nv ns ne nh left right : ℕ}

variable (vertex : Fin nv ≃ CheckerboardNativeCoupon x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.seed)
  (square : Fin ns ≃ PublicNegativeEdge x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success)
  (edge : Fin ne ≃ (PublicNegativeEdge x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool))
  (hosts : PublicBlackDart x.val.val.val.val.graph × Fin 2 ≃ Fin nh)
  (oldNames : EntranceFineLane
    (mixedSignedComparisonWidths (initialMixedSourceRoster ML MR DL DR M C divides)
      (initialMixedSourceSlot MR DR M C divides twoPower x)
      (initialMixedSourceSlot MR DR M C divides twoPower x) (fun _ => rfl)) ≃ Fin left ⊕ Fin right)

local notation "owner[" s "]" => (Sum.inl (squareBankEntranceOwner s) : Site)

variable {alphabet : ℕ} (slots : (RightCarryLabel period phasePeriod ⊕ RightCarryLabel period phasePeriod) ≃
    Fin alphabet)

local notation "names[" typed
    "]" => initialSquareBankRoster ML MR DL DR M C divides twoPower x coupons measured A placed old
  vertex square edge hosts oldNames typed
local notation "address[" typed "]" => entranceSocketAddress ∘ (names[typed]).wire
local notation "label[" e "]" => (.inr ⟨((slot) e,(slot) e),rfl⟩ : EntranceLabel count
  (id : (RightCarryLabel period phasePeriod ⊕ RightCarryLabel period phasePeriod) → _))

local notation "pay[" prior
    "]" => initialSquareBankExpandedPayment ML MR DL DR M C divides twoPower x coupons measured A placed prior

local notation "occupies" => initialSquareBankOccupation ML MR DL DR M C divides twoPower x coupons measured A placed vertex square edge
local notation "RightNumber" => ActualCurrentBank.numbering DR.finiteHost
local notation "LeftNumber" => ActualCurrentBank.numbering DL.finiteHost
local notation "Print" => OccupiedOwnerVacua.row RightNumber LeftNumber

local notation "paid[" typed "," prior "]" => fun c : Site => ((names[typed]).literalTemplate c,(pay[prior]) c)

local notation "exact[" typed "," prior "]" => fun a : V ⊕ (S × Bool) =>
  ((paid[typed,prior]) (entranceSitesWithSquareBanks.symm (.inl a)),(Print) ((occupies) a))

local notation "prefix[" typed "," prior
    "]" => List.ofFn ((exact[typed, prior]) ∘ entranceWithSquareBankVertex vertex square)

local notation "input[" typed "," prior
    "]" => initialSquareBankQueryInput ML MR DL DR M C divides twoPower x coupons measured A placed old
  vertex square edge hosts oldNames slots typed prior

local notation "choose[" typed "]" => fun i : Fin ne => (entranceLabelNumber slots label[edge i],
  List.ofFn (mixedEntranceComparisonOldSocket A placed.row (W) (size) (address[typed] ∘ Sum.inl) (edge i)))

variable (fallbackRow : PaidEntranceTemplate D.presentation) (fallback : CompletedEntranceCoupon D.presentation)

local notation "write" => (roster).paidEntranceTemplateRowsProgram slots coupons fallback
local notation "prepare[" typed "," prior
    "]" => (prepareSquarePaidQueryProgram DL DR fallbackRow).run (input[typed, prior])

/-- Reading the prepared prefix and each original comparison group
gives all literal paid rows in the atlas's single numbered order. -/
theorem initialSquareBankPaidRows_read
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i)))
    (oldPay : V → D.presentation.field.K) :
    (paidEntranceRosterRowsProgram D.presentation (write)).run (prepare[typed,oldPay]).1 =
      List.ofFn ((paid[typed,oldPay]) ∘ (names[typed]).coupon) := by
  rw [initialSquareBankPrepare_exact ML MR DL DR M C divides twoPower x coupons measured A placed old
    vertex square edge hosts oldNames slots typed oldPay fallbackRow]
  rw [paidEntranceRosterRowsProgram_run]
  let read := (paid[typed,oldPay]) ∘ (entranceSitesWithSquareBanks.symm
    : EntrancePaidSite (V ⊕ (S × Bool)) E ≃ Site)
  change _ = List.ofFn (read ∘ entrancePaidSiteNumber (entranceWithSquareBankVertex vertex square) edge)
  rw [entrancePaidSiteNumber_rows]
  simp only [List.map_ofFn]
  let kept := List.ofFn fun i => read (.inl (entranceWithSquareBankVertex vertex square i))
  change kept ++ ((List.ofFn (choose[typed])).mapIdx _).flatten = kept ++ _
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  apply congrArg (fun groups : List (List (PaidEntranceTemplate D.presentation)) => kept ++ groups.flatten)
  apply congrArg List.ofFn
  funext i
  rw [List.get_eq_getElem,List.getElem_ofFn]
  simp only [Fin.val_cast,Fin.eta]
  exact initialSquareBankComparison_rows ML MR DL DR M C divides twoPower x coupons measured A placed old
    vertex square edge hosts oldNames slots typed fallback i

/-- The paid writer prints precisely the placed legal layout and
reports the product of the actual paid factors in that layout. -/
theorem initialSquareBankPaidLayout_read
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i)))
    (oldPay : V → D.presentation.field.K) :
    let result := (paidEntranceLayoutProgram D.presentation (write)).run (prepare[typed,oldPay]).1
    result.1 = (names[typed]).layout ∧ result.2 = ∏ c : Site, (pay[oldPay]) c := by
  intro result
  let names := names[typed]
  have counts : (paidEntranceShoreCountsProgram D.presentation).run (prepare[typed,oldPay]).1 = names.shared := by
    rw [initialSquareBankPrepare_exact ML MR DL DR M C divides twoPower x coupons measured A placed old
      vertex square edge hosts oldNames slots typed oldPay fallbackRow]
    rw [paidEntranceShoreCountsProgram_run,List.length_ofFn]
    rfl
  dsimp only [result]
  rw [paidEntranceLayoutProgram_run,counts,
    initialSquareBankPaidRows_read ML MR DL DR M C divides twoPower x coupons measured A placed old
      vertex square edge hosts oldNames slots fallbackRow fallback typed oldPay]
  simp only [List.map_ofFn]
  refine ⟨rfl,?_⟩
  change (List.ofFn ((pay[oldPay]) ∘ names.coupon)).prod = _
  rw [List.prod_ofFn]
  exact names.coupon.prod_comp (pay[oldPay])

/-- Measured placement supplies legality for the exact raw input
to the polynomial-time paid writer. -/
def initialSquareBankLegalQueryInput
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i)))
    (oldPay : V → D.presentation.field.K) :
    LegalSquarePaidQueryInput DL DR fallbackRow (roster) slots coupons fallback := by
  refine ⟨input[typed,oldPay],?_⟩
  change NativeRailPlacement.Legal D.residuePalette
    ((paidEntranceLayoutProgram D.presentation (write)).run (prepare[typed,oldPay]).1).1
  rw [(initialSquareBankPaidLayout_read ML MR DL DR M C divides twoPower x coupons measured A placed old
    vertex square edge hosts oldNames slots fallbackRow fallback typed oldPay).1]
  exact initialSquareBankRoster_legal ML MR DL DR M C divides twoPower x coupons measured A placed old
    vertex square edge hosts oldNames typed

local notation "legal[" typed "," prior
    "]" => initialSquareBankLegalQueryInput ML MR DL DR M C divides twoPower x coupons measured A placed old
  vertex square edge hosts oldNames slots fallbackRow fallback typed prior
local notation "official" => squarePaidQueryWithVacuaProgram DL DR fallbackRow (roster) slots coupons fallback

end SymPlGH.Record
