module

public import SymPlGH.Problem.Placed.PlacedInitialSquarePiece
public import SymPlGH.Problem.Initial.InitialNativeRailEnds

/-!
# Read the two original incoming rails at the completed square

The old marks are recovered from the already selected signed arm
indices. The owner's native shores and currents use those same
directed original half-lanes.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.PlacedInitialSignedSquare

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Bridge.RotationWheel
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

local notation "before[" b "]" => (roster).encoding ((slot) (e,b))
local notation "leftSize" => (leftWord).arity
local notation "rightSize" => (rightWord).arity

/-- The other end of this measured half-lane is the actual
selected negative edge, with its original directed flag. -/
def incomingPort (side : Bool) (i : Fin (before[side]).arity) : Old :=
  ⟨⟨(.inl (e,side),true),i⟩,checkerboardNativeSignedRail_dst graph (run).success (run).seed (e,side)⟩

local notation "port[" b "," i "]" => incomingPort (ML := ML) (MR := MR) (DL := DL) (DR := DR)
  (M := M) (C := C) (divides := divides) (twoPower := twoPower) (x := x) (e := e) b i
local notation "leftArity" => congrArg (fun y => ((roster).encoding y).arity) S.leftSlot
local notation "rightArity" => congrArg (fun y => ((roster).encoding y).arity) S.rightSlot

/-- The reversed position of left lead `i` is the original port `i` on the true side. -/
theorem left_original_port (i : Fin leftSize) :
    S.names (Fin.castAdd rightSize i).rev = port[true,Fin.cast (leftArity).symm i] := by
  have oldName : (initialSignedSquareCaps D x e 1).val.1 = (.inl (e,true),true) :=
    initialSignedSquareCaps_name D x e 1
  apply Subtype.ext
  refine (S.oldLeft i).trans (Sigma.ext oldName ?_)
  exact (Fin.heq_ext_iff (congrArg (Width) oldName)).mpr rfl

/-- The reversed position of right lead `i` is the original port `i` on the false side. -/
theorem right_original_port (i : Fin rightSize) :
    S.names (Fin.natAdd leftSize i).rev = port[false,Fin.cast (rightArity).symm i] := by
  have oldName : (initialSignedSquareCaps D x e 0).val.1 = (.inl (e,false),true) :=
    initialSignedSquareCaps_name D x e 0
  apply Subtype.ext
  refine (S.oldRight i).trans (Sigma.ext oldName ?_)
  exact (Fin.heq_ext_iff (congrArg (Width) oldName)).mpr rfl

omit S measured A twoPower x e in
private theorem read_on_selected_slot {left right : RightCarryLabel period phasePeriod ⊕
    RightCarryLabel period phasePeriod}
    (same : left = right) (i : Fin (enc[right]).arity) :
    let arity := congrArg (fun y => ((roster).encoding y).arity) same
    let j := Fin.cast arity.symm i
    ((enc[left]).word j,(enc[left]).currents j) = ((enc[right]).word i,(enc[right]).currents i) := by
  subst right
  rfl

private theorem current_at_output (i : Fin (state).arity) :
    S.completedSquarePiece.socketCurrent (.inl (S.names i)) =
      D.residuePalette.vertexCurrent S.completed.owner.placed.gadget.input (S.completed.completedOutputPort i) := by
  have atPort := S.completedSquarePortOrder_old (S.names i)
  have num : S.completedSquarePortOrder.symm (.inl (S.names i)) = Fin.natAdd 4 i :=
    atPort.trans (congrArg (Fin.natAdd 4) (S.names.symm_apply_apply i))
  have read := ResidueBoundaryGadget.castMarkedWord_current S.native_contour S.completed.owner.placed.gadget
    (S.completedSquarePortOrder.symm (.inl (S.names i)))
  change S.completedSquarePiece.socketCurrent (.inl (S.names i)) =
    S.completed.owner.placed.gadget.portCurrent (S.completedSquarePortOrder.symm (.inl (S.names i))) at read
  exact read.trans (congrArg (S.completed.owner.placed.gadget.portCurrent) num)

/-- Every actual incoming occupied lane uses the measured
square's original shore and its negative junction current. -/
theorem originalIncoming_lead (s : Bool) (i : Fin (before[s]).arity) :
    S.completedSquareSide (.inl port[s,i]) = (before[s]).word i ∧
      D.residuePalette.CurrentNeutral ((before[s]).word i)
        (S.completedSquarePiece.socketCurrent (.inl port[s,i]) + (before[s]).currents i) := by
  cases s
  · obtain ⟨j,rfl⟩ := (finCongr (rightArity).symm).surjective i
    let h := (Fin.natAdd leftSize j).rev
    have atPort := S.right_original_port j
    have portName : S.names.symm port[false,Fin.cast (rightArity).symm j] = h :=
      (congrArg S.names.symm atPort.symm).trans (S.names.symm_apply_apply h)
    have word := read_on_selected_slot (ML := ML) (MR := MR) (DL := DL) (DR := DR) (M := M) (C := C)
      (divides := divides) S.rightSlot j
    have shore : S.completedSquareSide (.inl port[false,Fin.cast (rightArity).symm j]) =
        (before[false]).word (Fin.cast (rightArity).symm j) :=
      (congrArg (state).word portName).trans ((S.right_boundary j).1.trans (congrArg Prod.fst word).symm)
    have curr := (congrArg (fun p => S.completedSquarePiece.socketCurrent (.inl p)) atPort.symm).trans
      (S.current_at_output h)
    refine ⟨shore,?_⟩
    exact (congrArg₂ D.residuePalette.CurrentNeutral (congrArg Prod.fst word)
      (congrArg₂ Add.add curr (congrArg Prod.snd word))).mpr (S.right_old_current j)
  · obtain ⟨j,rfl⟩ := (finCongr (leftArity).symm).surjective i
    let h := (Fin.castAdd rightSize j).rev
    have atPort := S.left_original_port j
    have portName : S.names.symm port[true,Fin.cast (leftArity).symm j] = h :=
      (congrArg S.names.symm atPort.symm).trans (S.names.symm_apply_apply h)
    have word := read_on_selected_slot (ML := ML) (MR := MR) (DL := DL) (DR := DR) (M := M) (C := C)
      (divides := divides) S.leftSlot j
    have shore : S.completedSquareSide (.inl port[true,Fin.cast (leftArity).symm j]) =
        (before[true]).word (Fin.cast (leftArity).symm j) :=
      (congrArg (state).word portName).trans ((S.left_boundary j).1.trans (congrArg Prod.fst word).symm)
    have curr := (congrArg (fun p => S.completedSquarePiece.socketCurrent (.inl p)) atPort.symm).trans
      (S.current_at_output h)
    refine ⟨shore,?_⟩
    exact (congrArg₂ D.residuePalette.CurrentNeutral (congrArg Prod.fst word)
      (congrArg₂ Add.add curr (congrArg Prod.snd word))).mpr (S.left_old_current j)

include S in
/-- The original owner has only these two actual old incoming
words, with no unnamed seam or extra output. -/
theorem incomingPorts_cover (p : Old) :
    ∃ s : Bool, ∃ i : Fin (before[s]).arity, p = port[s,i] := by
  obtain ⟨j,rfl⟩ := S.names.surjective p
  obtain ⟨k,rfl⟩ := (Fin.revPerm (n := (state).arity)).surjective j
  refine Fin.addCases (m := leftSize) (n := rightSize) (fun i => ?_) (fun i => ?_) k
  · exact ⟨true,Fin.cast (leftArity).symm i,S.left_original_port i⟩
  · exact ⟨false,Fin.cast (rightArity).symm i,S.right_original_port i⟩

end SymPlGH.Record.PlacedInitialSignedSquare
