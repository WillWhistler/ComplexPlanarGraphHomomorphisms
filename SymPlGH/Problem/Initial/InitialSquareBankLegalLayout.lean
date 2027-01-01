module

public import SymPlGH.Problem.Initial.InitialSquareBankSeparation
public import SymPlGH.Problem.Initial.InitialSquareBankCurrents
public import SymPlGH.Problem.SquareBankEntranceRosterNames

/-!
# The literal numbered layout of the complete square entrance

The measured expanded graph supplies both the plane drawing and
the exact neutral-current proofs for its printed shared vertices.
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

section Numbered

variable {nv ns ne nh left right : ℕ}

/-- The original vertices and signed comparison groups retain
their own names, with exactly the two paid sources per original
square in the new prefix. -/
def initialSquareBankRoster (vertex : Fin nv ≃ V) (square : Fin ns ≃ S) (edge : Fin ne ≃ E) (hosts : Host ≃ Fin nh)
    (oldNames : EntranceFineLane (W) ≃ Fin left ⊕ Fin right)
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i))) :
    NativeSeamRosterNames (squareBankEntranceSeam (oldEnds)) (squareBankEntranceShore (oldSide)) (physicalPieces) :=
  squareBankEntranceRosterNames (oldEnds) (oldSide) (physicalPieces) vertex square edge hosts oldNames
    (fun i => (typed i).symm) (fun _ => rfl) (fun _ _ _ => rfl)

/-- The actual expanded roster is a legal input for the exact paid
query compiler, with its complete measured connector placement. -/
theorem initialSquareBankRoster_legal (vertex : Fin nv ≃ V) (square : Fin ns ≃ S) (edge : Fin ne ≃ E)
    (hosts : Host ≃ Fin nh)
    (oldNames : EntranceFineLane (W) ≃ Fin left ⊕ Fin right)
    (typed : ∀ i, shoreSide (oldNames i) = (oldSide) (.inl (.inl i))) :
    NativeRailPlacement.Legal D.residuePalette
      (initialSquareBankRoster ML MR DL DR M C divides twoPower x coupons measured A placed old
        vertex square edge hosts oldNames typed).layout := by
  have hostEnds (h : Host) : (G).src (.inr h) ≠ (G).dst (.inr h) := by
    obtain ⟨v,source⟩ := checkerboardNativeRailSkeleton_src_site graph (run).success (run).seed (.inr h)
    obtain ⟨f,target⟩ := checkerboardNativeHostRail_dst_face graph (run).success (run).seed h
    exact fun same => Sum.inl_ne_inr (source.symm.trans (same.trans target))
  exact squareBankEntranceRoster_legal (oldEnds) (oldSide) (physicalPieces) _
    (initialSquareBankConnectorPlacement ML MR DL DR M C divides twoPower x coupons measured A placed old)
    (mixedEntranceSeam_injective (G) (W) hostEnds)
    (initialSquareBankEntrance_currentNeutral ML MR DL DR M C divides twoPower x coupons measured A placed old)

end Numbered

end SymPlGH.Record
