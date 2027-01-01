module

public import SymPlGH.Problem.Initial.InitialSquareBankEntrancePieces
public import SymPlGH.Problem.Entrance.EntranceSquareBankContraction

/-!
# Contract the exact square-bank atlas at the original socket names

The old square and its completed owner use the same measured
outer pins. Only the two new source pairs are summed away.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers NativeOrderedRailPiece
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

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "S" => PublicNegativeEdge graph (run).success
local notation "E" => (S × Bool)
local notation "Host" => (PublicBlackDart graph × Fin 2)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))

variable (placed : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured A coupons)
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

local notation "oldPort" => MixedEntrancePort (G) (W)
local notation "oldEnds" => mixedEntranceEnds (G) (W)
local notation "oldSide" => mixedEntranceRailShore A placed.row (W) (J) (size)
local notation "Site" => (EntrancePaidSite V E ⊕ (S × Bool))

open scoped BigOperators

local notation "BankPins" => (S → (Fin 2 → Fin q) × (Fin 2 → Fin q))
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "NewSeam" => squareBankEntranceSeam (oldEnds)
local notation "Completion" => fun s : S => (placed.square s).completed

attribute [local irreducible] initialMixedSourceSlot

local notation "Seam" => mixedEntranceSeam (G) (W)
abbrev InitialSquareBankContraction.OldPiece (v : V) := NativeOrderedRailPiece D.residuePalette ((oldPort) (.inl v))
  ((oldSide) ∘ (Seam) (.inl v))
open InitialSquareBankContraction

variable (sites : ∀ v, OldPiece ML MR DL DR M C divides twoPower x coupons measured A placed v)

local notation "original" => mixedEntrancePieces A placed.row (W) (J) (size) sites
local notation "ModifiedBase" => mixedEntranceGraph A placed.row (W) (J) (size) sites
local notation "Pieces" => squareBankEntrancePieces (oldEnds) (oldSide) (original)
  (completedSquareEntrancePiece ML MR DL DR M C divides twoPower x coupons measured A placed)
  (fun p => paidSquareEntranceSource ML MR DL DR M C divides twoPower x coupons measured A placed p.1 p.2)
local notation "ModifiedAdded" => squareBankEntranceGraph (oldEnds) (oldSide) (Pieces)

local notation "Base" => mixedEntranceGraph A placed.row (W) (J) (size) old.old
local notation
    "Added" => initialSquareBankEntranceGraph ML MR DL DR M C divides twoPower x coupons measured A placed old

end SymPlGH.Record
