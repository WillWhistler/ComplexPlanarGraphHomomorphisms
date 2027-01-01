module

public import SymPlGH.Problem.Placed.PlacedInitialSquareRead
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry
public import SymPlGH.Problem.CompletedEntranceTemplate
public import SymPlGH.Problem.Entrance.EntranceNativePieces

/-!
# Name the actual completed square ports for the common seam graph

The first four physical entries are the two marked input banks.
The old output entries keep their original measured fine-lane names.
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
open PlanarCounting.Statement (toPlanarHomGraph)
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

def PlacedInitialSquarePiece.bankSlot : Bool × Fin 2 ≃ Fin 4 :=
  Equiv.ofBijective (fun p => completedVacuumSlot p.1 p.2) (by decide)
open PlacedInitialSquarePiece

local notation "Port" => (Old ⊕ (Bool × Fin 2))

/-- The concrete marked contour names the physical square's
original old lanes and the two distinct two-entry bank slots. -/
def completedSquarePortOrder : Fin (4+(state).arity) ≃ Port :=
  finSumFinEquiv.symm.trans ((bankSlot.symm.sumCongr S.names).trans (Equiv.sumComm _ _))

/-- An old port comes after the four bank positions in the completed square port order. -/
theorem completedSquarePortOrder_old (p : Old) :
    (S.completedSquarePortOrder).symm (.inl p) = Fin.natAdd 4 (S.names.symm p) := rfl

/-- The completed square port order places the bank port `(b, i)` at its vacuum slot, among the
    first four positions. -/
theorem completedSquarePortOrder_bank (b : Bool) (i : Fin 2) :
    (S.completedSquarePortOrder).symm (.inr (b,i)) = Fin.castAdd (state).arity (completedVacuumSlot b i) := rfl

/-- Keep the square's own output shores and the literal bank
shore at each corresponding marked input. -/
def completedSquareSide : Port → Bool :=
  Sum.elim ((state).word ∘ S.names.symm) Prod.fst

/-- The actual paid contour agrees with the measured old and bank socket names. -/
theorem native_contour :
    operatorContour (Fin.append (neutralChannelWord true) (neutralChannelWord false)) (state).word =
      S.completedSquareSide ∘ S.completedSquarePortOrder := by
  funext n
  obtain ⟨p,rfl⟩ := (S.completedSquarePortOrder).symm.surjective n
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rcases p with (old | ⟨b,i⟩)
  · rw [S.completedSquarePortOrder_old,operatorContour,Fin.append_right]
    rfl
  · rw [S.completedSquarePortOrder_bank,operatorContour,Fin.append_left]
    cases b
    · change Fin.append (neutralChannelWord true) (neutralChannelWord false) (Fin.natAdd 2 i).rev.rev = false
      rw [Fin.rev_rev,Fin.append_right]
      fin_cases i <;> rfl
    · change Fin.append (neutralChannelWord true) (neutralChannelWord false) (Fin.castAdd 2 i).rev.rev = true
      rw [Fin.rev_rev,Fin.append_left]
      fin_cases i <;> rfl

/-- The measured square owner is the same paid gadget with its
boundary indexed by the original physical seam names. -/
def completedSquarePiece : NativeOrderedRailPiece D.residuePalette Port S.completedSquareSide :=
  nameSockets S.completed.owner.placed.gadget S.completedSquarePortOrder S.native_contour

/-- Relabelling the completed square's sockets keeps its actual measured drawing. -/
def completedSquareDrawing :
    PlaneDrawing (toPlanarHomGraph (S.completedSquarePiece.gadget.input.graph.val.toGraph
      (Classical.choose S.completedSquarePiece.gadget.input.graph.property))) :=
  namedEntranceCouponDrawing S.completed.owner.placed.gadget S.completedSquarePortOrder S.native_contour S.drawing

/-- Completing the square drawing keeps its support. -/
theorem completedSquareDrawing_support : S.completedSquareDrawing.support = S.drawing.support :=
  S.drawing.support_transport _

private theorem completedSquareSocket_at (p : Port) :
    S.completedSquareDrawing.point (S.completedSquarePiece.ports p) =
      S.drawing.point (S.completed.owner.placed.gadget.ports (S.completedSquarePortOrder.symm p)) :=
  namedEntranceCouponDrawing_port S.completed.owner.placed.gadget S.completedSquarePortOrder S.native_contour S.drawing p

/-- An old port of the completed square piece is drawn at the corresponding fine ribbon point. -/
theorem completedSquarePiece_old (p : Old) :
    S.completedSquareDrawing.point (S.completedSquarePiece.ports (.inl p)) =
      (fineRibbonDrawing A.strip A.strips (Width)).point (p.val,!p.val.1.2) := by
  rw [S.completedSquareSocket_at,S.completedSquarePortOrder_old]
  exact (S.outAt (S.names.symm p)).trans (congrArg
    (fun t : Old => (fineRibbonDrawing A.strip A.strips (Width)).point (t.val,!t.val.1.2))
      (S.names.apply_symm_apply p))

/-- The bank ports of the completed square piece are drawn at the completed right and left ports. -/
theorem completedSquarePiece_bank (i : Fin 2) :
    S.completedSquareDrawing.point (S.completedSquarePiece.ports (.inr (true,i))) =
        S.drawing.point (S.completed.completedRightPort i) ∧
    S.completedSquareDrawing.point (S.completedSquarePiece.ports (.inr (false,i))) =
        S.drawing.point (S.completed.completedLeftPort i) := by
  constructor
  · rw [S.completedSquareSocket_at,S.completedSquarePortOrder_bank]
    rfl
  · rw [S.completedSquareSocket_at,S.completedSquarePortOrder_bank]
    rfl

/-- The paid template uses the same local graph and marked slots
as the measured owner. Its old-address word is the measured
retained fine contour. -/
theorem completedSquarePiece_template (address : Port → TemplateSocket) :
    let out := fun i => address (.inl (S.names i))
    let right := fun i : Fin 2 => address (.inr (true,i))
    let left := fun i : Fin 2 => address (.inr (false,i))
    (completedEntranceTemplateProgram D.presentation).run
        (S.completed.completedLocalCoupon,((List.ofFn right,List.ofFn left),List.ofFn out)) =
      S.completedSquarePiece.templateOccurrence S.completedSquarePiece.order address := by
  intro out right left
  let num := S.completedSquarePortOrder
  have ⟨same_graph,physical,identity,sockets⟩ := S.completed.completedEntranceTemplateProgram_exact right left out
  have literal : S.completedSquarePiece.templateOccurrence S.completedSquarePiece.order address =
      (S.completed.owner.placed.gadget.input,List.ofFn (localSocketNumber ∘ S.completed.owner.placed.gadget.ports),
        List.range (4+(state).arity),List.ofFn (address ∘ num)) :=
    nameSockets_templateOccurrence_physicalOrder _ _ _ _
  rw [literal]
  apply Prod.ext same_graph
  apply Prod.ext physical
  apply Prod.ext identity
  refine sockets.trans (congrArg List.ofFn ?_)
  funext i
  obtain ⟨p,rfl⟩ := num.symm.surjective i
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rcases p with (old | ⟨b,j⟩)
  · change operatorContour (Fin.append right left) out (S.completedSquarePortOrder.symm (.inl old)) = address (.inl old)
    rw [S.completedSquarePortOrder_old,operatorContour,Fin.append_right]
    exact congrArg (address ∘ Sum.inl) (S.names.apply_symm_apply old)
  · change operatorContour (Fin.append right left) out (S.completedSquarePortOrder.symm (.inr (b, j))) =
      address (.inr (b, j))
    rw [S.completedSquarePortOrder_bank,operatorContour,Fin.append_left]
    cases b
    · change Fin.append right left (Fin.natAdd 2 j).rev.rev = _
      rw [Fin.rev_rev,Fin.append_right]
    · change Fin.append right left (Fin.castAdd 2 j).rev.rev = _
      rw [Fin.rev_rev,Fin.append_left]

local notation "Vertex" => CheckerboardNativeCoupon graph (run).success (run).seed

/-- The paid original square row keeps its original owner address.
Its output columns are the original fine marks in physical contour order. -/
def numberedSquareSelection {nv : ℕ} (vertex : Fin nv ≃ Vertex) (oldAddress : Old → TemplateSocket) :
    ℕ × (PaidEntranceReceipt D.presentation × List TemplateSocket) :=
  ((vertex.symm (squareVertex)).val,(S.completed.paidTemplateReceipt,List.ofFn (oldAddress ∘ S.names)))

end SymPlGH.Record.PlacedInitialSignedSquare
