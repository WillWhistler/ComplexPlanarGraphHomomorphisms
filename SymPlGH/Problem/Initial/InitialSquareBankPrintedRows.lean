module

public import SymPlGH.Problem.Initial.InitialSquareBankLegalLayout
public import SymPlGH.Problem.Placed.PlacedInitialSquarePaidRows

/-!
# The measured original square and both sources in the emitted roster

The selected receipt has the same three templates and field factors
as the actual expanded graph. Its bank addresses are the allocated
two shared positions on each shore for the original square's rank.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.NativeRailPiece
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

/-- At the exact original source rank, the emitted owner and bank
rows are the three literal pieces of the expanded measured graph. -/
theorem initialSquareBankRoster_paidRows
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i))) (i : Fin ns) :
    let names := initialSquareBankRoster ML MR DL DR M C divides twoPower x coupons measured A placed old
      vertex square edge hosts oldNames typed
    let s := square i
    let placedSquare := placed.square s
    let selection := placedSquare.numberedSquareSelection vertex ((names).socketAddress owner[s] ∘ Sum.inl)
    let right := fun j : Fin 2 => (true,right+(j.val+2*i.val))
    let left := fun j : Fin 2 => (false,left+nh+(j.val+2*i.val))
    (emitPaidEntranceReceipt DL DR).run (selection.2.1,((List.ofFn right,List.ofFn left),selection.2.2)) =
      [((names).literalTemplate owner[s],(placedSquare.completed.owner.scale : D.presentation.field.K)),
        ((names).literalTemplate (.inr (s, false)), ((DL.paidPacketVacuum placedSquare.completed.leftLabel).scale :
            D.presentation.field.K)),
        ((names).literalTemplate (.inr (s, true)), ((DR.paidPacketVacuum placedSquare.completed.rightLabel).scale :
            D.presentation.field.K))] := by
  intro names s placedSquare selection rightWord leftWord
  let address := (names).socketAddress owner[s]
  have atBank (b : Bool) (j : Fin 2) :
      address (.inr (b,j)) = (b,(if b then right else left+nh)+(j.val+2*i.val)) := by
    change entranceSocketAddress
      (mixedEntranceSquareBankRailNumber oldNames hosts edge.symm square.symm
        (squareBankEntranceSeam (oldEnds) owner[s] (.inr (b,j)))) = _
    rw [squareBankEntranceSeam_owner,mixedEntranceSquareBankRailNumber_square]
    rw [show square.symm s = i from square.symm_apply_apply i]
  have rightReads : (fun j : Fin 2 => address (.inr (true,j))) = rightWord := funext (atBank true)
  have leftReads : (fun j : Fin 2 => address (.inr (false,j))) = leftWord := funext (atBank false)
  have bankSockets (b : Bool) : (names).socketAddress (.inr (s,b)) = (fun j : Fin 2 => address (.inr (b,j))) := by
    funext j
    change entranceSocketAddress
        (mixedEntranceSquareBankRailNumber oldNames hosts edge.symm square.symm
            (squareBankEntranceSeam (oldEnds) (.inr (s, b)) j)) =
      entranceSocketAddress
        (mixedEntranceSquareBankRailNumber oldNames hosts edge.symm square.symm
            (squareBankEntranceSeam (oldEnds) owner[s] (.inr (b, j))))
    rw [squareBankEntranceSeam_source,squareBankEntranceSeam_owner]
  let J₀ := placedSquare.completed
  let L₀ := completedEntranceBankPiece DL J₀.leftLabel
  let R₀ := completedEntranceBankPiece DR J₀.rightLabel
  change (emitPaidEntranceReceipt DL DR).run
      (J₀.paidTemplateReceipt, ((List.ofFn rightWord, List.ofFn leftWord),
          List.ofFn (fun j => address (.inl (placedSquare.names j))))) =
    [(placedSquare.completedSquarePiece.templateOccurrence placedSquare.completedSquarePiece.order address,
        (J₀.owner.scale : D.presentation.field.K)),
     (L₀.templateOccurrence L₀.order ((names).socketAddress (.inr (s,false))),
        ((DL.paidPacketVacuum J₀.leftLabel).scale : D.presentation.field.K)),
     (R₀.templateOccurrence R₀.order ((names).socketAddress (.inr (s,true))),
        ((DR.paidPacketVacuum J₀.rightLabel).scale : D.presentation.field.K))]
  rw [bankSockets false,bankSockets true,← rightReads,← leftReads]
  exact placedSquare.paidRows_atPlaced address

end SymPlGH.Record
