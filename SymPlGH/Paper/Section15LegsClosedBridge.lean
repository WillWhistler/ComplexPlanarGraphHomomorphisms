module

public import SymPlGH.Paper.Section15LegsDiagramsValue

/-!
# Closed diagrams and closed instances

The closed case of Lemma 15.6(a). An instance with tagged weights is an ordered gadget without
terminals, and conversely; its value is the value of that gadget. The diagram of an instance has
its value, and the instance of a closed diagram has its value times a product over the wires of a
fixed nonzero constant.

* `CyclicTaggedInput.toClosedGadget`, `CyclicBoundaryGadget.toTaggedInput`: an instance as a
  gadget without terminals, and back;
* `CyclicTaggedInput.closedDiagram`, `CyclicTaggedInput.closedDiagram_value`: the diagram of an
  instance, with the same value;
* `ClosedLegDiagram.toTaggedInput_value`: the instance of a closed diagram, for a numbering of its
  vertices and a list of its edges, has the value of the diagram times
  `(s_L^T)^{2 w_L} (s_R^T)^{2 w_R}`, `w_L` and `w_R` the numbers of wires of the two sides;
* `ClosedLegDiagram.listedBits`: the encoding of a closed diagram by the list of its tensors, its
  weights and its wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom PlanarCounting.Statement
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.LegRelay
open scoped BigOperators

/-! ### Drawings in the upper half-plane -/

/-- The map `(x, y) ↦ (x, e^y)` of the plane onto the upper half-plane. -/
def closedUpperMap : C(ℝ × ℝ, ℝ × ℝ) :=
  ⟨fun p => (p.1, Real.exp p.2), by fun_prop⟩

theorem closedUpperMap_injective : Function.Injective closedUpperMap := by
  intro p p' h
  simp only [closedUpperMap, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Real.exp_injective h.2)

/-- A plane drawing moved into the upper half-plane. -/
def closedUpperDrawing {V E : Type} {G : PlanarHom.MultiGraph V E} (d : PlanarHom.MultiGraph.PlaneDrawing G) :
    PlanarHom.MultiGraph.PlaneDrawing G where
  point v := closedUpperMap (d.point v)
  point_injective := closedUpperMap_injective.comp d.point_injective
  curve e := closedUpperMap.comp (d.curve e)
  curve_zero e := by simp [d.curve_zero]
  curve_one e := by simp [d.curve_one]
  interior_injective e f s t hs ht h :=
    d.interior_injective e f s t hs ht (closedUpperMap_injective h)
  interior_avoids e t ht v h := d.interior_avoids e t ht v (closedUpperMap_injective h)

/-- A plane graph without terminals has an ordered boundary. -/
theorem PlaneInput.hasOrderedBoundary_closed (g : PlaneInput)
    (ports : Fin 0 ↪ Fin g.val.leftVertices ⊕ Fin g.val.rightVertices) : g.HasOrderedBoundary ports := by
  obtain ⟨d⟩ := Classical.choose_spec g.property
  refine ⟨closedUpperDrawing (toPlanarHomDrawing d), fun v => show (0 : ℝ) ≤ Real.exp _ from (Real.exp_pos _).le,
    fun e t _ => show (0 : ℝ) < Real.exp _ from Real.exp_pos _, fun i => i.elim0, fun i => i.elim0⟩

/-! ### Instances and gadgets without terminals -/

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {T : ℕ}

/-- The empty list of terminals. -/
def closedPorts (V : Type) : Fin 0 ↪ V := ⟨Fin.elim0, fun i => i.elim0⟩

/-- At a gadget without terminals, the value is the value of the instance of its graph and its
weights. -/
theorem ResidueBoundaryGadget.tensor_closed {word : Fin 0 → Bool} (H : ResidueBoundaryGadget R word)
    (x : Fin 0 → Fin l ⊕ Fin r) : H.tensor x = fieldedValue P H.input := by
  classical
  unfold ResidueBoundaryGadget.tensor
  rw [ite_eq_left (fun i => i.elim0)]
  have hL : ∀ v, (portState H.ports x (.inl v)).bind leftState = none := by
    intro v
    have : ¬ ∃ i, H.ports i = Sum.inl v := fun ⟨i, _⟩ => i.elim0
    simp [portState]
  have hR : ∀ v, (portState H.ports x (.inr v)).bind rightState = none := by
    intro v
    have : ¬ ∃ i, H.ports i = Sum.inr v := fun ⟨i, _⟩ => i.elim0
    simp [portState]
  simp only [hL, hR]
  unfold FieldedInput.pinnedValue weightedEdgeTableValue fieldedValue
  simp [pinnedMarkWeight]

namespace CyclicTaggedInput

/-- **An instance as a gadget without terminals.** -/
def toClosedGadget (I : CyclicTaggedInput R T) : CyclicBoundaryGadget R T (Fin.elim0 : Fin 0 → Bool) where
  graph := I.graph
  ports := closedPorts _
  typed i := i.elim0
  ordered := PlaneInput.hasOrderedBoundary_closed I.graph _
  left := I.left
  right := I.right
  leftLift := I.leftLift
  rightLift := I.rightLift
  leftClosed v _ := I.leftClosed v
  rightClosed v _ := I.rightClosed v

/-- The gadget of an instance has the value of the instance. -/
theorem toClosedGadget_tensor (I : CyclicTaggedInput R T) (leftDivides : R.leftOrder ∣ T)
    (rightDivides : R.rightOrder ∣ T) (x : Fin 0 → Fin l ⊕ Fin r) :
    (I.toClosedGadget.toLocal leftDivides rightDivides).tensor x = I.value := by
  rw [ResidueBoundaryGadget.tensor_closed]
  rfl

theorem terminalTag_closed {word : Fin 0 → Bool} (G : CyclicBoundaryGadget R T word) (positive : 0 < T) :
    G.terminalTag positive = Fin.elim0 := funext fun i => i.elim0

/-- **The diagram of an instance**: every edge becomes the edge tensor, every vertex a copying
tensor closed by its weights. -/
def closedDiagram (positive : 0 < T) (I : CyclicTaggedInput R T) : ClosedLegDiagram R T where
  toLegShape := I.toClosedGadget.legShape positive
  leftLift := (I.toClosedGadget.legDiagram positive).leftLift
  rightLift := (I.toClosedGadget.legDiagram positive).rightLift
  legal := terminalTag_closed I.toClosedGadget positive ▸ (I.toClosedGadget.legDiagram positive).legal
  plane := (I.toClosedGadget.legDiagram positive).plane

/-- The diagram of an instance has the value of the instance. -/
theorem closedDiagram_value (positive : 0 < T) (leftDivides : R.leftOrder ∣ T)
    (rightDivides : R.rightOrder ∣ T) (I : CyclicTaggedInput R T) :
    (I.closedDiagram positive).value = I.value := by
  have h := congrFun (I.toClosedGadget.legDiagram_value positive leftDivides rightDivides) Fin.elim0
  rw [toClosedGadget_tensor] at h
  exact h

end CyclicTaggedInput

namespace CyclicBoundaryGadget

/-- **A gadget without terminals as an instance.** -/
def toTaggedInput {word : Fin 0 → Bool} (G : CyclicBoundaryGadget R T word) : CyclicTaggedInput R T where
  graph := G.graph
  left := G.left
  right := G.right
  leftLift := G.leftLift
  rightLift := G.rightLift
  leftClosed v := G.leftClosed v fun ⟨i, _⟩ => i.elim0
  rightClosed v := G.rightClosed v fun ⟨i, _⟩ => i.elim0

/-- The instance of a gadget without terminals has the value of the gadget. -/
theorem toTaggedInput_value {word : Fin 0 → Bool} (G : CyclicBoundaryGadget R T word)
    (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T) (x : Fin 0 → Fin l ⊕ Fin r) :
    G.toTaggedInput.value = (G.toLocal leftDivides rightDivides).tensor x := by
  rw [ResidueBoundaryGadget.tensor_closed]
  rfl

end CyclicBoundaryGadget

namespace ClosedLegDiagram

open LegShape

/-- The free legs of a closed diagram: none. -/
theorem card_termL : Fintype.card (TermL (Fin.elim0 : Fin 0 → Bool)) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun i => i.1.elim0⟩

theorem card_termR : Fintype.card (TermR (Fin.elim0 : Fin 0 → Bool)) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun i => i.1.elim0⟩

/-- **The instance of a closed diagram**, for a numbering of the vertices of its gadget and a list
of the edges. -/
def toTaggedInput (positive : 0 < T) (D : ClosedLegDiagram R T) {a b : ℕ}
    (φL : D.toLegShape.LV ≃ Fin a) (φR : D.toLegShape.RV ≃ Fin b)
    (L : List (D.toLegShape.LV × D.toLegShape.RV))
    (hL : (L : Multiset (D.toLegShape.LV × D.toLegShape.RV)) = D.toLegShape.gadgetEdges Fin.elim0 positive) :
    CyclicTaggedInput R T :=
  (D.toGadget positive φL φR L hL
    (D.toLegShape.nonempty_gadget_drawn Fin.elim0 positive D.plane L hL)).toTaggedInput

/-- **The value of the instance of a closed diagram**: the value of the diagram times
`(s_L^T)^{2 w_L} (s_R^T)^{2 w_R}`, with `w_L`, `w_R` the numbers of wires of the two sides. -/
theorem toTaggedInput_value (positive : 0 < T) (leftDivides : R.leftOrder ∣ T)
    (rightDivides : R.rightOrder ∣ T) (I : BundleIdentity P T) (D : ClosedLegDiagram R T) {a b : ℕ}
    (φL : D.toLegShape.LV ≃ Fin a) (φR : D.toLegShape.RV ≃ Fin b)
    (L : List (D.toLegShape.LV × D.toLegShape.RV))
    (hL : (L : Multiset (D.toLegShape.LV × D.toLegShape.RV)) = D.toLegShape.gadgetEdges Fin.elim0 positive) :
    (D.toTaggedInput positive φL φR L hL).value =
      (I.leftScale ^ T) ^ (2 * D.leftWireCount) * (I.rightScale ^ T) ^ (2 * D.rightWireCount) * D.value := by
  unfold toTaggedInput
  rw [CyclicBoundaryGadget.toTaggedInput_value _ leftDivides rightDivides Fin.elim0,
    D.toGadget_tensor positive _ _ _ hL _ I leftDivides rightDivides Fin.elim0,
    ← D.toLegShape.value_eq_mainValue Fin.elim0 D.legal Fin.elim0]
  have cl : Fintype.card (D.toLegShape.LL × Bool) = 2 * D.leftWireCount := by
    simp only [LegShape.LL, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_termL,
      Fintype.card_bool]
    ring
  have cr : Fintype.card (D.toLegShape.RL × Bool) = 2 * D.rightWireCount := by
    simp only [LegShape.RL, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_termR,
      Fintype.card_bool]
    ring
  rw [cl, cr]
  rfl

/-! ### The encoding by the list of tensors -/

/-- The bit encoding of the records of closed diagrams in which every number of tensors is written
as a list of that length. -/
abbrev legDiagramListedBits (P : Presentation l r) (T : ℕ) : BitEncoding (LegDiagramRecord P T) :=
  prodBitEncoding (prodBitEncoding unaryNatBitEncoding (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding))
    (prodBitEncoding
      (prodBitEncoding (listBitEncoding (prodBitEncoding (finBitEncoding P.leftFields.length) (finBitEncoding T)))
        (listBitEncoding (prodBitEncoding (finBitEncoding P.rightFields.length) (finBitEncoding T))))
      (prodBitEncoding (listBitEncoding (legWireRecordBits T)) (listBitEncoding (legWireRecordBits T))))

/-- **The encoding of a closed diagram as an input**: the list of its tensors (its copying tensors
of the two sides and its edges, one symbol each), the list of its weights with their degrees, and
the lists of its wires of the two sides, each with the degree of its first end and its two ends. -/
def listedBits (R : ResiduePalette P) (T : ℕ) : BitEncoding (ClosedLegDiagram R T) where
  encode G := (legDiagramListedBits P T).encode G.record
  decode word :=
    open Classical in
    if h : ∃ G : ClosedLegDiagram R T, (legDiagramListedBits P T).encode G.record = word
    then some (Classical.choose h) else none
  decode_encode G := by
    have h : ∃ parsed : ClosedLegDiagram R T,
        (legDiagramListedBits P T).encode parsed.record = (legDiagramListedBits P T).encode G.record := ⟨G, rfl⟩
    rw [dite_eq_left h]
    exact congrArg some (record_injective
      ((legDiagramListedBits P T).encode_injective (Classical.choose_spec h)))

end ClosedLegDiagram

end SymPlGH.TwoSorted
