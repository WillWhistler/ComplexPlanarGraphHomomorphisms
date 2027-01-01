module

public import SymPlGH.Problem.Marked.MarkedBinaryStrip
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins
public import PlanarHom.PlanarFaces

/-!
# The single physical edge as a signed source turn

Both orientations use one original edge with its two exposed vertices.
The input current is minus one and the output current is plus one.
Turning the ordered cut gives the transpose of the same coefficient
table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom PlanarHom.MultiGraph
open scoped Classical Matrix BigOperators

abbrev sourceTurnCode : GraphCode := ⟨1, 1, [(0, 0)]⟩

theorem sourceTurnCode_valid : sourceTurnCode.Valid := by
  intro e
  fin_cases e
  exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

def sourceTurnVertices : (Bool ⊕ Empty) ≃ (Fin 1 ⊕ Fin 1) where
  toFun := Sum.elim (fun b => if b then .inr 0 else .inl 0) Empty.elim
  invFun := Sum.elim (fun _ => .inl false) (fun _ => .inl true)
  left_inv := by
    rintro (b | b)
    · cases b <;> rfl
    · exact b.elim
  right_inv := by
    rintro (v | v) <;> rw [Fin.eq_zero v] <;> rfl

def sourceTurnIncidence :
    IncidenceEquiv (TwoTerminal.parallelEdges 1) (toPlanarHomGraph (sourceTurnCode.toGraph sourceTurnCode_valid)) :=
  ⟨sourceTurnVertices, Equiv.refl _, fun e => by fin_cases e; rfl, fun e => by fin_cases e; rfl⟩

def sourceTurnDrawing :=
  (binaryStripOrderedDrawing (TwoTerminal.StripDrawing.parallelEdges 1)).transport sourceTurnIncidence

abbrev sourceTurnInput : PlaneInput :=
  ⟨sourceTurnCode, sourceTurnCode_valid, fromPlanarHomGraph_isPlane ⟨sourceTurnDrawing.drawing⟩⟩

def sourceTurnPorts : Fin 2 ↪ ShoreVertices sourceTurnInput.val :=
  OrderedPortDrawing.renamedPorts (binaryStripPorts Empty) sourceTurnVertices sourceTurnVertices.injective

theorem sourceTurnPorts_left : sourceTurnPorts 0 = .inl 0 := rfl
theorem sourceTurnPorts_right : sourceTurnPorts 1 = .inr 0 := rfl

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

def sourceTurnForwardGadget :
    ResidueBoundaryGadget R (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) where
  input := noFieldsInput P sourceTurnInput
  ports := sourceTurnPorts
  typed i := by fin_cases i <;> rfl
  ordered := ⟨sourceTurnDrawing.drawing, sourceTurnDrawing.nonnegative, sourceTurnDrawing.curves,
    sourceTurnDrawing.axis, sourceTurnDrawing.order⟩
  legal := by
    constructor
    · intro v privateVertex
      exact (privateVertex ⟨0, sourceTurnPorts_left.trans (congrArg Sum.inl (Fin.eq_zero v).symm)⟩).elim
    · intro v privateVertex
      exact (privateVertex ⟨1, sourceTurnPorts_right.trans (congrArg Sum.inr (Fin.eq_zero v).symm)⟩).elim

theorem sourceTurnForwardGadget_current (i : Fin 2) :
    (sourceTurnForwardGadget R).portCurrent i = 1 := by
  fin_cases i
  · change R.vertexCurrent (noFieldsInput P sourceTurnInput) (sourceTurnPorts 0) = 1
    rw [sourceTurnPorts_left]
    simp [ResiduePalette.vertexCurrent, ResiduePalette.currentAt, TwinPhaseCompletionData.boundaryVertexDegree,
      noFieldsInput, sourceTurnCode, GraphCode.leftDegree]
  · change R.vertexCurrent (noFieldsInput P sourceTurnInput) (sourceTurnPorts 1) = 1
    rw [sourceTurnPorts_right]
    simp [ResiduePalette.vertexCurrent, ResiduePalette.currentAt, TwinPhaseCompletionData.boundaryVertexDegree,
      noFieldsInput, sourceTurnCode, GraphCode.rightDegree]

/-- The original edge read from left to right. -/
def markedSourceTurnTranspose :
    MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)
      (fun _ => -1) (fun _ => 1) where
  gadget := sourceTurnForwardGadget R
  entry _ := by rw [sourceTurnForwardGadget_current, add_neg_cancel]; rfl
  exit _ := by rw [sourceTurnForwardGadget_current, sub_self]; rfl

/-- The original edge read from right to left, at the prescribed
incoming and outgoing charges. -/
def markedSourceTurn :
    MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => -1) (fun _ => 1) where
  gadget := (sourceTurnForwardGadget R).turnOperatorCut
  entry _ := by
    rw [ResidueBoundaryGadget.turnOperatorCut_entryCurrent, sourceTurnForwardGadget_current, add_neg_cancel]
    rfl
  exit _ := by
    rw [ResidueBoundaryGadget.turnOperatorCut_exitCurrent, sourceTurnForwardGadget_current, sub_self]
    rfl

/-- The table of the marked source turn is the transpose of the table of the transposed source
    turn. -/
theorem markedSourceTurn_table_transpose :
    (markedSourceTurn R).table = (markedSourceTurnTranspose R).tableᵀ := by
  ext out inp
  exact (sourceTurnForwardGadget R).turnOperatorCut_tensor out inp

set_option backward.isDefEq.respectTransparency false in
private theorem source_turn_pinned_value (x : Fin l) (y : Fin r) :
    (noFieldsInput P sourceTurnInput).pinnedValue (fun _ => some x) (fun _ => some y) = P.block x y := by
  rw [noFieldsInput_pinnedValue_eq_weightedEdgeTableValue]
  change weightedEdgeTableValue sourceTurnCode sourceTurnCode_valid (fun _ => P.block)
    (fun _ a => if a = x then 1 else 0) (fun _ b => if b = y then 1 else 0) = _
  have edgeValue (a : Fin 1 → Fin l) (b : Fin 1 → Fin r) :
      (∏ e : Fin sourceTurnCode.edges.length,
        P.block (a ⟨(sourceTurnCode.edges.get e).1, (sourceTurnCode_valid e).1⟩)
          (b ⟨(sourceTurnCode.edges.get e).2, (sourceTurnCode_valid e).2⟩)) = P.block (a 0) (b 0) := by
    have same (e : Fin sourceTurnCode.edges.length) :
        P.block (a ⟨(sourceTurnCode.edges.get e).1, (sourceTurnCode_valid e).1⟩)
          (b ⟨(sourceTurnCode.edges.get e).2, (sourceTurnCode_valid e).2⟩) = P.block (a 0) (b 0) := by
      fin_cases e
      rfl
    simp only [same, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_one _
  simp only [weightedEdgeTableValue, edgeValue, Fin.prod_univ_one]
  have read :
      (∑ a : Fin 1 → Fin l, ∑ b : Fin 1 → Fin r,
        P.block (a 0) (b 0) * (if a 0 = x then 1 else 0) * (if b 0 = y then 1 else 0)) =
      ∑ i : Fin l, ∑ j : Fin r, P.block i j * (if i = x then 1 else 0) * (if j = y then 1 else 0) := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l))
    intro a
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r))
    intro b
    rfl
  change (∑ a : Fin 1 → Fin l, ∑ b : Fin 1 → Fin r,
    P.block (a 0) (b 0) * (if a 0 = x then 1 else 0) * (if b 0 = y then 1 else 0)) = _
  rw [read]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

set_option backward.isDefEq.respectTransparency false in
/-- Reading the marked turn on its declared shores gives the
single original interaction entry, with coefficient one. -/
theorem markedSourceTurn_table (x : Fin l) (y : Fin r) :
    (markedSourceTurn R).table (fun _ => Sum.inl x) (fun _ => Sum.inr y) = P.block x y := by
  rw [markedSourceTurn_table_transpose, Matrix.transpose_apply]
  let pins := operatorContour (fun _ : Fin 1 => Sum.inl (β := Fin r) x) (fun _ : Fin 1 => Sum.inr (α := Fin l) y)
  change (sourceTurnForwardGadget R).tensor pins = _
  have correct : ∀ i, shoreSide (pins i) = operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) i := by
    intro i
    fin_cases i <;> rfl
  simp only [ResidueBoundaryGadget.tensor, ite_eq_left correct]
  have left (v : Fin 1) :
      (portState (sourceTurnForwardGadget R).ports pins (.inl v)).bind leftState = some x := by
    rw [Fin.eq_zero v, ← sourceTurnPorts_left]
    exact congrArg (fun value => value.bind leftState)
      (portState_atPort (sourceTurnForwardGadget R).ports pins 0)
  have right (v : Fin 1) :
      (portState (sourceTurnForwardGadget R).ports pins (.inr v)).bind rightState = some y := by
    rw [Fin.eq_zero v, ← sourceTurnPorts_right]
    exact congrArg (fun value => value.bind rightState)
      (portState_atPort (sourceTurnForwardGadget R).ports pins 1)
  change (noFieldsInput P sourceTurnInput).pinnedValue _ _ = _
  exact (congrArg₂ (noFieldsInput P sourceTurnInput).pinnedValue (funext left) (funext right)).trans
    (source_turn_pinned_value x y)

end SymPlGH.TwoSorted
