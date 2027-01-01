module

public import SymPlGH.Problem.Placed.PlacedInitialSignedSquare
public import SymPlGH.Problem.Entrance.EntranceSharedCurrents
public import SymPlGH.Problem.Entrance.EntranceFiredComparisonContraction

/-!
# The completed original square's marked currents and paid table

Both retained old words have their original shores and opposite
junction currents. The two bank sources recover the exact square
table with the measured owner's literal three field factors.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record.PlacedInitialSignedSquare

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Bridge.RotationWheel
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical Matrix BigOperators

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

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

variable {ML MR DL DR M C divides twoPower x e measured A}

variable (S : PlacedInitialSignedSquare ML MR DL DR M C divides twoPower x e measured A)

local notation "state" => initialSharedSignedSquareState ML MR DL DR M C divides S.left S.right S.leftPower S.rightPower
local notation "paid" => initialSharedSignedSquare ML MR DL DR M C divides S.left S.right S.leftPower S.rightPower
local notation "leftWord" => enc[.inl S.left]
local notation "rightWord" => enc[.inr S.right]

/-- The left boundary port `i` of the initial square state, at the reversed position `i`, has the
    type of the left word at `i` and the negated current. -/
theorem left_boundary (i : Fin (leftWord).arity) :
    let p : Fin (state).arity := (Fin.castAdd (rightWord).arity i).rev
    (state).word p = (leftWord).word i ∧ (state).currents p = -(leftWord).currents i := by
  intro p
  constructor
  · change Fin.append (leftWord).word (rightWord).word p.rev = _
    simp only [p,Fin.rev_rev,Fin.append_left]
  · change -(Fin.append (leftWord).currents (rightWord).currents p.rev) = _
    simp only [p,Fin.rev_rev,Fin.append_left]

/-- The right boundary port `i` of the initial square state, at the reversed position `a + i`, has
    the type of the right word at `i` and the negated current. -/
theorem right_boundary (i : Fin (rightWord).arity) :
    let p : Fin (state).arity := (Fin.natAdd (leftWord).arity i).rev
    (state).word p = (rightWord).word i ∧ (state).currents p = -(rightWord).currents i := by
  intro p
  constructor
  · change Fin.append (leftWord).word (rightWord).word p.rev = _
    simp only [p,Fin.rev_rev,Fin.append_right]
  · change -(Fin.append (leftWord).currents (rightWord).currents p.rev) = _
    simp only [p,Fin.rev_rev,Fin.append_right]

/-- The current at each left lead of the completed square, plus the lead's own current, is neutral
    for its shore. -/
theorem left_old_current (i : Fin (leftWord).arity) :
    let p : Fin (state).arity := (Fin.castAdd (rightWord).arity i).rev
    D.residuePalette.CurrentNeutral ((leftWord).word i)
      (D.residuePalette.vertexCurrent S.completed.owner.placed.gadget.input (S.completed.completedOutputPort p) +
        (leftWord).currents i) := by
  intro p
  obtain ⟨shore,charge⟩ := S.left_boundary i
  have read := S.completed.owner.placed.exit p
  change D.residuePalette.CurrentNeutral ((state).word p)
    (D.residuePalette.vertexCurrent S.completed.owner.placed.gadget.input (S.completed.completedOutputPort p) -
      (state).currents p) at read
  rw [shore,charge,sub_neg_eq_add] at read
  exact read

/-- The current at each right lead of the completed square, plus the lead's own current, is neutral
    for its shore. -/
theorem right_old_current (i : Fin (rightWord).arity) :
    let p : Fin (state).arity := (Fin.natAdd (leftWord).arity i).rev
    D.residuePalette.CurrentNeutral ((rightWord).word i)
      (D.residuePalette.vertexCurrent S.completed.owner.placed.gadget.input (S.completed.completedOutputPort p) +
        (rightWord).currents i) := by
  intro p
  obtain ⟨shore,charge⟩ := S.right_boundary i
  have read := S.completed.owner.placed.exit p
  change D.residuePalette.CurrentNeutral ((state).word p)
    (D.residuePalette.vertexCurrent S.completed.owner.placed.gadget.input (S.completed.completedOutputPort p) -
      (state).currents p) at read
  rw [shore,charge,sub_neg_eq_add] at read
  exact read

end SymPlGH.Record.PlacedInitialSignedSquare
