module

public import SymPlGH.Problem.Placed.PlacedInitialSquarePiece
public import SymPlGH.Problem.Entrance.EntranceSquarePaidQuery

/-!
# The emitted square owner and its two exact paid bank rows
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.PlacedInitialSignedSquare

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Bridge.RotationWheel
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
  (e : PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run
      x).val.success)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "enc[" key "]" => (roster).encoding key
local notation "squareVertex" => Sum.inr (Sum.inl e)
local notation "site" => Sum.inl (squareVertex)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)
local notation "Old" => EntranceSitePort (G) (Width) (site)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

variable {ML MR DL DR M C divides twoPower x e measured A}

variable (S : PlacedInitialSignedSquare ML MR DL DR M C divides twoPower x e measured A)

local notation "state" => initialSharedSignedSquareState ML MR DL DR M C divides S.left S.right S.leftPower S.rightPower
local notation "leftWord" => enc[.inl S.left]
local notation "rightWord" => enc[.inr S.right]

local notation "Port" => (Old ⊕ (Bool × Fin 2))

/-- All three literal rows emitted from the selected receipt
use the same measured marks and all three exact field payments. -/
theorem paidRows_atPlaced (address : Port → TemplateSocket) :
    let J := S.completed
    let out := fun i => address (.inl (S.names i))
    let right := fun i : Fin 2 => address (.inr (true,i))
    let left := fun i : Fin 2 => address (.inr (false,i))
    let L := completedEntranceBankPiece DL J.leftLabel
    let Q := completedEntranceBankPiece DR J.rightLabel
    (emitPaidEntranceReceipt DL DR).run (J.paidTemplateReceipt,((List.ofFn right,List.ofFn left),List.ofFn out)) =
      [(S.completedSquarePiece.templateOccurrence S.completedSquarePiece.order address,
          (J.owner.scale : D.presentation.field.K)),
        (L.templateOccurrence L.order left,((DL.paidPacketVacuum J.leftLabel).scale : D.presentation.field.K)),
        (Q.templateOccurrence Q.order right,((DR.paidPacketVacuum J.rightLabel).scale : D.presentation.field.K))] := by
  intro J out right left L Q
  rw [J.emitPaidTemplateReceipt_at, S.completedSquarePiece_template address]
  have leftTemplate : L.templateOccurrence L.order left =
    ((DL.paidPacketVacuum J.leftLabel).placed.gadget.input,
      List.ofFn (localSocketNumber ∘ DL.paidVacuumPorts J.leftLabel),[0,1],List.ofFn left) :=
    nameSockets_templateOccurrence_physicalOrder _ _ _ _
  have rightTemplate : Q.templateOccurrence Q.order right =
    ((DR.paidPacketVacuum J.rightLabel).placed.gadget.input,
      List.ofFn (localSocketNumber ∘ DR.paidVacuumPorts J.rightLabel),[0,1],List.ofFn right) :=
    nameSockets_templateOccurrence_physicalOrder _ _ _ _
  first | rw [leftTemplate,rightTemplate] | (rw [leftTemplate]; dsimp only; rw [rightTemplate])

end SymPlGH.Record.PlacedInitialSignedSquare
