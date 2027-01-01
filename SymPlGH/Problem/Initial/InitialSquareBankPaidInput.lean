module

public import SymPlGH.Problem.Initial.InitialSquareBankPrintedRows
public import SymPlGH.Problem.Entrance.EntranceSquareOrdinaryRows
public import SymPlGH.Problem.Mixed.MixedEntranceTemplateRead

/-!
# Read the original paid query input on the measured expanded graph

The old fixed owners, original square selections and comparison
selections retain their original numeric bands and physical names.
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

/-- The real old occurrences, the executed square selections,
and the actual comparison socket words share one counted layout input. -/
def initialSquareBankQueryInput
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i)))
    (oldPay : V → D.presentation.field.K) : EntranceSquarePaidQueryInput D.presentation :=
  let names := names[typed]
  let old := List.ofFn fun j =>
    let v := vertex j
    let C := old.old v
    ((C.templateOccurrence C.order
        (names.socketAddress (.inl (.inl v)) ∘ squareBankRetainedPort (old := (oldPort)) (.inl v)), oldPay v),
            (none, none))
  let squares := List.ofFn fun j =>
    let s := square j
    (placed.square s).numberedSquareSelection vertex (names.socketAddress owner[s] ∘ Sum.inl)
  let picks := List.ofFn fun j =>
    let e := edge j
    (entranceLabelNumber slots label[e],
      List.ofFn (mixedEntranceComparisonOldSocket A placed.row (W) (size) (address[typed] ∘ Sum.inl) e))
  ((old,squares),((left+nh,right),picks))

/-- Each unchanged comparison keeps its old group, using
the two exact bank pairs after the expanded original prefix. -/
theorem initialSquareBankComparison_rows
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i)))
    (fallback : CompletedEntranceCoupon D.presentation) (i : Fin ne) :
    let e := edge i
    let out := mixedEntranceComparisonOldSocket A placed.row (W) (size) (address[typed] ∘ Sum.inl) e
    let paid := (roster).paidEntranceTemplateRowsProgram slots coupons fallback
    let counts := (left+nh+ns*2,right+ns*2)
    let names := names[typed]
    (numberedPaidEntranceRowProgram D.presentation paid).run
        (counts,(i.val,entranceLabelNumber slots label[e],List.ofFn out)) =
      [(names.literalTemplate (.inl (.inr (.inl e))),(((J) e).owner.scale : D.presentation.field.K)),
        (names.literalTemplate (.inl (.inr (.inr (e, false)))),
            ((DL.paidPacketVacuum ((J) e).leftLabel).scale : D.presentation.field.K)),
        (names.literalTemplate (.inl (.inr (.inr (e, true)))),
            ((DR.paidPacketVacuum ((J) e).rightLabel).scale : D.presentation.field.K))] := by
  intro e out paid counts names
  let wire := address[typed] ∘ Sum.inl
  have shared (b : Bool) (j : Fin 2) :
      (b,(if b then right+ns*2 else left+nh+ns*2)+(j.val+2*i.val)) =
        wire (.inl (.inr (e,b,j))) := by
    symm
    change entranceSocketAddress (mixedEntranceSquareBankRailNumber oldNames hosts edge.symm square.symm
      (.inl (.inl (.inr (e,b,j))))) = _
    rw [mixedEntranceSquareBankRailNumber_comparison]
    rw [show edge.symm e = i from edge.symm_apply_apply i]
  rw [numberedPaidEntranceRowProgram_run]
  change paid.run (entranceLabelNumber slots label[e],
    ((List.ofFn (fun j : Fin 2 => (true,right+ns*2+(j.val+2*i.val))),
      List.ofFn (fun j : Fin 2 => (false,left+nh+ns*2+(j.val+2*i.val)))),List.ofFn out)) = _
  rw [show (fun j : Fin 2 => (true,right+ns*2+(j.val+2*i.val))) = _ from funext (shared true),
    show (fun j : Fin 2 => (false,left+nh+ns*2+(j.val+2*i.val))) = _ from funext (shared false)]
  rw [(roster).paidEntranceTemplateRowsProgram_at slots coupons fallback]
  rw [mixedEntranceComparisonTemplate_eq A placed.row (W) (J) (size) wire e]
  let L₀ := completedEntranceBankPiece DL ((J) e).leftLabel
  let R₀ := completedEntranceBankPiece DR ((J) e).rightLabel
  have bank (b : Bool) : ∀ j : Fin 2,
      names.socketAddress (.inl (.inr (.inr (e,b)))) j = wire (.inl (.inr (e,b,j))) := by
    intro j
    change entranceSocketAddress (names.wire (squareBankEntranceSeam (oldEnds)
      (.inl (.inr (.inr (e,b)))) j)) = _
    exact congrArg (entranceSocketAddress ∘ names.wire)
      (squareBankEntranceSeam_old (oldEnds) (.inr (.inr (e,b))) j)
  have leftTemplate : names.literalTemplate (.inl (.inr (.inr (e,false)))) =
      ((DL.paidPacketVacuum ((J) e).leftLabel).placed.gadget.input,
        List.ofFn (localSocketNumber ∘ DL.paidVacuumPorts ((J) e).leftLabel),[0,1],
        List.ofFn (fun j : Fin 2 => wire (.inl (.inr (e,false,j))))) := by
    change L₀.templateOccurrence L₀.order (names.socketAddress (.inl (.inr (.inr (e,false))))) = _
    rw [funext (bank false)]
    exact nameSockets_templateOccurrence_physicalOrder _ _ _ _
  have rightTemplate : names.literalTemplate (.inl (.inr (.inr (e,true)))) =
      ((DR.paidPacketVacuum ((J) e).rightLabel).placed.gadget.input,
        List.ofFn (localSocketNumber ∘ DR.paidVacuumPorts ((J) e).rightLabel),[0,1],
        List.ofFn (fun j : Fin 2 => wire (.inl (.inr (e,true,j))))) := by
    change R₀.templateOccurrence R₀.order (names.socketAddress (.inl (.inr (.inr (e,true))))) = _
    rw [funext (bank true)]
    exact nameSockets_templateOccurrence_physicalOrder _ _ _ _
  let comparison := mixedEntranceComparisonPiece A placed.row (W) (J) (size) e
  have ownerTemplate : comparison.templateOccurrence comparison.order
      (wire ∘ mixedEntranceSeam (G) (W) (.inr (.inl e))) = names.literalTemplate (.inl (.inr (.inl e))) := by
    change _ = comparison.templateOccurrence comparison.order (names.socketAddress (.inl (.inr (.inl e))))
    apply congrArg (comparison.templateOccurrence comparison.order)
    funext p
    exact (congrArg (entranceSocketAddress ∘ names.wire) (squareBankEntranceSeam_old (oldEnds) (.inr (.inl e)) p)).symm
  first | rw [ownerTemplate,leftTemplate,rightTemplate] | (rw [ownerTemplate, leftTemplate]; dsimp only; rw [rightTemplate])

end SymPlGH.Record
