module

public import SymPlGH.Problem.Initial.InitialSquareBankPaidInput
public import SymPlGH.Problem.Entrance.EntranceSquarePrefixRead

/-!
# The original paid entrance prefix after attaching both square banks

The preparation program preserves the old nonsquare rows and marks.
Each original square selects its exact three paid rows and keeps the
numbers of both occupied sources in the same assembled prefix.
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

/-- The multiplier of each literal site in the expanded atlas. -/
def initialSquareBankExpandedPayment (oldPay : V → D.presentation.field.K) :
    (Site) → D.presentation.field.K
  | .inl (.inl (.inr (.inl s))) => (placed.square s).completed.owner.scale
  | .inl (.inl v) => oldPay v
  | .inl (.inr (.inl e)) => ((J) e).owner.scale
  | .inl (.inr (.inr (e,false))) => (DL.paidPacketVacuum ((J) e).leftLabel).scale
  | .inl (.inr (.inr (e,true))) => (DR.paidPacketVacuum ((J) e).rightLabel).scale
  | .inr (s,false) => (DL.paidPacketVacuum (placed.square s).completed.leftLabel).scale
  | .inr (s,true) => (DR.paidPacketVacuum (placed.square s).completed.rightLabel).scale

local notation "pay[" prior
    "]" => initialSquareBankExpandedPayment ML MR DL DR M C divides twoPower x coupons measured A placed prior

/-- The retained-prefix owner slots refer to the actual attached
paid sources in the same layout. Other original sites are vacant. -/
def initialSquareBankOccupation :
    V ⊕ (S × Bool) → OccupiedOwnerVacua DR.Label DL.Label
  | .inl (.inr (.inl s)) =>
    entranceSquareOccupiedVacua vertex square edge s (placed.square s).completed.rightLabel
      (placed.square s).completed.leftLabel
  | _ => (none,none)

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

private theorem prefix_typed_vertex {Alpha Beta : Type}
    (vertices : Fin nv ≃ Alpha) (squares : Fin ns ≃ Beta) (i : Fin (nv+ns*2)) :
    (vertices.sumCongr (squares.prodCongr (Equiv.refl Bool)))
        (entranceWithSquareBankVertex (Equiv.refl (Fin nv)) (Equiv.refl (Fin ns)) i) =
      entranceWithSquareBankVertex vertices squares i := by
  unfold entranceWithSquareBankVertex
  simp only [Equiv.trans_apply]
  cases finSumFinEquiv.symm i <;> rfl

/-- The same run provides the exact expanded rows, the comparison
keys, and the original occupied source addresses. -/
theorem initialSquareBankPrepare_exact
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i)))
    (oldPay : V → D.presentation.field.K) (fallbackRow : PaidEntranceTemplate D.presentation) :
    (prepareSquarePaidQueryProgram DL DR fallbackRow).run (input[typed,oldPay]) =
      (((left+nh+ns*2,right+ns*2),((prefix[typed,oldPay]).map Prod.fst,List.ofFn (choose[typed]))),
        (prefix[typed,oldPay]).map Prod.snd) := by
  let names := names[typed]
  let originalRows (j : Fin nv) : EntrancePaidOwnerRow D.presentation :=
    let v := vertex j
    let piece := old.old v
    ((piece.templateOccurrence piece.order
      (names.socketAddress (.inl (.inl v)) ∘ squareBankRetainedPort (old := (oldPort)) (.inl v)),oldPay v),(none,none))
  let picked (i : Fin ns) := (placed.square (square i)).numberedSquareSelection vertex
    (names.socketAddress owner[square i] ∘ Sum.inl)
  let row := paid[typed,oldPay]
  let completed (i : Fin ns) : EntrancePaidSquareRow D.presentation :=
    let s := square i
    ((vertex.symm (.inr (.inl s))).val,row owner[s],(row (.inr (s,false)),row (.inr (s,true))),
        (placed.square s).completed.paidTemplateReceipt.2)
  let owner : Fin ns ↪ Fin nv :=
    ⟨fun i => vertex.symm (.inr (.inl (square i))),
      fun _ _ h => square.injective (Sum.inl.inj (Sum.inr.inj (vertex.symm.injective h)))⟩
  let write := prepareSquarePaidQueryProgram DL DR fallbackRow
  change write.run ((List.ofFn originalRows,List.ofFn picked),((left+nh,right),List.ofFn (choose[typed]))) = _
  rw [prepareSquarePaidQueryProgram_run,List.length_ofFn]
  let rendered := (List.ofFn picked).mapIdx fun i c =>
    let rows := (emitPaidEntranceReceipt DL DR).run (c.2.1,
      ((List.ofFn (fun j : Fin 2 => (true,right+(j.val+2*i))),
        List.ofFn (fun j : Fin 2 => (false,left+nh+(j.val+2*i)))),c.2.2))
    (c.1,rows[0]?.getD fallbackRow,(rows[1]?.getD fallbackRow,rows[2]?.getD fallbackRow),c.2.1.2)
  have renderedRows : rendered = List.ofFn completed := by
    dsimp only [rendered]
    rw [List.mapIdx_eq_ofFn]
    simp only [List.length_ofFn]
    apply congrArg List.ofFn
    funext i
    rw [List.get_eq_getElem,List.getElem_ofFn]
    simp only [Fin.val_cast,Fin.eta]
    rw [initialSquareBankRoster_paidRows ML MR DL DR M C divides twoPower x coupons measured A placed old
      vertex square edge hosts oldNames typed i]
    rfl
  change
    (((left+nh+ns*2,right+ns*2),(((entrancePaidSquarePrefixProgram D.presentation fallbackRow).run
      (List.ofFn originalRows,rendered)).map Prod.fst,List.ofFn (choose[typed]))),
        ((entrancePaidSquarePrefixProgram D.presentation fallbackRow).run (List.ofFn originalRows, rendered)).map
            Prod.snd) = _
  rw [renderedRows]
  let convert := vertex.sumCongr (square.prodCongr (Equiv.refl Bool))
  let expected := (exact[typed,oldPay]) ∘ convert
  have prep :=
    entrancePaidSquarePrefixProgram_numbered fallbackRow originalRows completed owner (fun _ => rfl) expected
      (by
        intro j untouched
        have notSquare (s : S) : vertex j ≠ .inr (.inl s) := by
          intro same
          apply untouched
          refine ⟨square.symm s,?_⟩
          change vertex.symm (.inr (.inl (square (square.symm s)))) = j
          rw [Equiv.apply_symm_apply,← same,Equiv.symm_apply_apply]
        generalize hv : vertex j = v
        have apart : ∀ s : S, v ≠ .inr (.inl s) := fun s => hv ▸ notSquare s
        change (exact[typed,oldPay]) (.inl (vertex j)) = _
        dsimp only [originalRows]
        rw [hv]
        rcases v with ext | s | trace
        · rfl
        · exact (apart s rfl).elim
        · rfl)
      (by
        intro i
        change (exact[typed,oldPay]) (.inl (vertex (owner i))) = _
        have found : vertex (owner i) = .inr (.inl (square i)) := vertex.apply_symm_apply _
        rw [found]
        change (row owner[square i],(Print)
          (entranceSquareOccupiedVacua vertex square edge (square i)
            (placed.square (square i)).completed.rightLabel (placed.square (square i)).completed.leftLabel)) = _
        rw [entranceSquareOccupiedVacua_row vertex square edge RightNumber LeftNumber i]
        rfl)
      (by
        intro i b
        change (exact[typed,oldPay]) (.inr (square i,b)) = _
        cases b <;> rfl)
  rw [prep]
  have composed :
      expected ∘ entranceWithSquareBankVertex (Equiv.refl (Fin nv)) (Equiv.refl (Fin ns)) =
        (exact[typed,oldPay]) ∘ entranceWithSquareBankVertex vertex square := by
    funext i
    exact congrArg (exact[typed,oldPay]) (prefix_typed_vertex vertex square i)
  rw [composed]

end SymPlGH.Record
