module

public import SymPlGH.Problem.Initial.InitialSquareBankPaidScalar
public import SymPlGH.Problem.Initial.InitialIncomingRibbons
public import SymPlGH.Problem.Mixed.MixedEntranceVertexPins
public import SymPlGH.Core.Native.NativeSourceOneSocketCoordinates
public import SymPlGH.Core.Native.NativeSourceOneNetworkValue
/-!
# The exact original signed square in its two incoming charts
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical Matrix Kronecker BigOperators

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

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))

variable (placed : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured A coupons)
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

variable (s : PublicNegativeEdge x.val.val.val.val.graph
  ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success)

local notation "node" => (.inr (.inl s) : V)
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "Host" => (PublicBlackDart graph × Fin 2)
local notation "Inlet" => {e : Wire // (G).dst e = node}
local notation "Outlet" => {e : Wire // (G).src e = node}
local notation "original" => initialMixedOriginalSegment ML MR DL DR M C divides
local notation "Raw" => EntranceWithHosts (fun e => ((original) ((slot) e)).Index) (Fin q)
local notation "incoming" => initialSquareIncomingOrder graph (run).success (run).seed s
local notation "square" => placed.square s
local notation "tag[" b "]" => (if b then Sum.inl (square).left else Sum.inr (square).right)
local notation "physical[" b "]" => (roster).encoding tag[b]
local notation "arrival[" e "]" => ((roster).comparison ((slot) e) ((slot) e) rfl).1
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "FinWord" => EntranceWithHosts (fun e => Fin arrival[e].arity → Colour) (Fin 1 → Colour)

theorem chosen_slot (b : Bool) : (slot) (s,b) = tag[b] := by
  cases b
  · exact (square).rightSlot
  · exact (square).leftSlot

omit [Nonempty (Fin q)] in
theorem chosen_wire (b : Bool) : (incoming b).val = .inl (s,b) :=
  initialSquareIncomingOrder_wire graph (run).success (run).seed s b

/-- The raw colours of an incoming wire of a square. -/
def initialSquareRawColour (b : Bool) : (Raw) (incoming b).val ≃ ((original) tag[b]).Index :=
  Equiv.cast ((congrArg (Raw) (chosen_wire x s b)).trans
    (congrArg (fun u => ((original) u).Index) (chosen_slot ML MR DL DR M C divides twoPower x coupons measured A placed s
        b)))

private def squareFineWord (b : Bool) : (FinWord) (incoming b).val ≃ (Fin physical[b].arity → Colour) :=
  Equiv.cast ((congrArg (FinWord) (chosen_wire x s b)).trans
    (congrArg (fun u => Fin ((roster).encoding u).arity → Colour)
      (chosen_slot ML MR DL DR M C divides twoPower x coupons measured A placed s b)))

local notation "rawColour[" b
    "]" => initialSquareRawColour ML MR DL DR M C divides twoPower x coupons measured A placed s b
local notation "fineWord[" b "]" => squareFineWord ML MR DL DR M C divides twoPower x coupons measured A placed s b

/-- The raw colours of both incoming wires as a pair of indices. -/
def initialSquareRawPairChart :
    ((e : Inlet) → (Raw) e.val) ≃ (((original) tag[true]).Index × ((original) tag[false]).Index) :=
  (orderedSocketPair (Fin.revPerm.trans (finTwoEquiv.trans (incoming))) (fun e : Inlet => (Raw) e.val)).trans
    ((rawColour[true]).prodCongr (rawColour[false]))

local notation "pairChart" => initialSquareRawPairChart ML MR DL DR M C divides twoPower x coupons measured A placed s

/-- The two original directed inputs of the signed square recover
exactly the occupied pair of the original cut. -/
def initialSquareOriginalValue (pin : (e : Inlet) → (Raw) e.val) : ℂ :=
  initialSharedSignedSquareOccupied ML MR DL DR M C divides (square).left (square).right
    (square).leftPower (square).rightPower () ((pairChart) pin)

local notation "inChart" => mixedEntranceChart (H := Host) (l := q) (r := q) (fun e => arrival[e].ambientInclusion)

attribute [local irreducible] initialMixedSourceSlot

local notation "BareSquare" => initialSharedSignedSquare ML MR DL DR M C divides (square).left (square).right
  (square).leftPower (square).rightPower
local notation "FineOut" => EntranceWithHosts (H := Host) (fun e => Fin ((roster).encoding ((slot) e)).arity → Colour)
  (Fin 1 → Colour)
local notation "PinWord" => fun (z : (e : Inlet) → (FinWord) e.val) =>
  Fin.append (fineWord[true] (z (incoming true))) (fineWord[false] (z (incoming false)))

local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation
    "startGauge" => mixedEntranceUnits (H := Host) (fun e => ((roster).encoding ((slot) e)).encoded.cut.gauge)
local notation "endGauge" => mixedEntranceUnits (H := Host) (fun e => arrival[e].encoded.cut.gauge)
local notation "squareGauge" => (↑(1 / (physical[true].encoded.cut.gauge * physical[false].encoded.cut.gauge)) : ℂ)
local notation "assigned" => initialSquareOriginalValue ML MR DL DR M C divides twoPower x coupons measured A placed s
local notation "outChart" => mixedEntranceChart (H := Host) (l := q) (r := q)
  (fun e => ((roster).encoding ((slot) e)).ambientInclusion)
local notation "simpleTable" => initialSharedSignedSquareOccupied ML MR DL DR M C divides (square).left (square).right
  (square).leftPower (square).rightPower

end SymPlGH.Record
