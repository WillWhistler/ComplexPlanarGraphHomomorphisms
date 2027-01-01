module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# Exposed mark products on ordered boundaries

Erasing the exposed mark rows keeps the actual ordered graph. At a
pinned assignment their former product is a diagonal multiplier of
the unmarked tensor. A finite family of possible terminal products
therefore suffices to compare the two finite-raw-type conditions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool}

/-- Delete only those mark rows that belong to exposed ports. -/
def stripTerminalMarks (G : ResidueBoundaryGadget R word) : ResidueBoundaryGadget R word :=
  G.retableOnGraph
    (fun v => if Sum.inl v ∈ Set.range G.ports then [] else G.input.leftMarks v)
    (fun v => if Sum.inr v ∈ Set.range G.ports then [] else G.input.rightMarks v)
    ⟨fun v off => by simpa only [ite_eq_right off] using G.legal.1 v off,
     fun v off => by simpa only [ite_eq_right off] using G.legal.2 v off⟩

/-- Stripping the terminal marks leaves unmarked terminals. -/
theorem stripTerminalMarks_unmarked (G : ResidueBoundaryGadget R word) :
    G.stripTerminalMarks.UnmarkedTerminals :=
  ⟨fun _ terminal => ite_eq_left terminal,fun _ terminal => ite_eq_left terminal⟩

/-- Stripping terminal marks keeps the charge. -/
@[simp] theorem stripTerminalMarks_charge (G : ResidueBoundaryGadget R word) :
    G.stripTerminalMarks.charge = G.charge := rfl

def markWeight_twoSortedStripTerminalMarks (G : ResidueBoundaryGadget R word)
    (v : ShoreVertices G.input.graph.val) (colour : Fin l ⊕ Fin r) : P.field.K :=
  match v,colour with
  | .inl v,.inl x => gradedProductTable P.leftFields (G.input.leftMarks v) x
  | .inr v,.inr y => gradedProductTable P.rightFields (G.input.rightMarks v) y
  | _,_ => 1

/-- The marked unary factor at each exposed port, read at its pinned colour. -/
def terminalMarkProduct (G : ResidueBoundaryGadget R word) (colour : Fin n → Fin l ⊕ Fin r) :
    P.field.K :=
  ∏ i, G.markWeight_twoSortedStripTerminalMarks (G.ports i) (colour i)

private theorem weight_at_pin {A K : Type*} [DecidableEq A] [CommSemiring K]
    (pin : Option A) (marked stripped : A → K)
    (off : pin = none → stripped = marked)
    (on : pin ≠ none → ∀ a, stripped a = 1) (a : A) :
    marked a * pinIndicator pin a =
      (pin.map marked).getD 1 * (stripped a * pinIndicator pin a) := by
  cases pin with
  | none => simp [pinIndicator,off rfl]
  | some b =>
    by_cases same : a = b
    · subst a
      simp [pinIndicator,on (by simp)]
    · simp [pinIndicator,same]

private theorem product_markWeight_at_pins (G : ResidueBoundaryGadget R word)
    (colour : Fin n → Fin l ⊕ Fin r) :
    ((∏ v, ((boundaryLeftPin G.ports colour v).map
        (gradedProductTable P.leftFields (G.input.leftMarks v))).getD 1) *
      ∏ v, ((boundaryRightPin G.ports colour v).map
        (gradedProductTable P.rightFields (G.input.rightMarks v))).getD 1) =
      G.terminalMarkProduct colour := by
  rw [terminalMarkProduct,← prod_portState, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    unfold boundaryLeftPin
    rcases portState G.ports colour (.inl v) with _ | (x | y) <;> rfl
  · apply Finset.prod_congr rfl
    intro v _
    unfold boundaryRightPin
    rcases portState G.ports colour (.inr v) with _ | (x | y) <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor of a gadget is the terminal mark product times the tensor of the stripped gadget. -/
theorem tensor_eq_terminalMarkProduct_mul (G : ResidueBoundaryGadget R word)
    (colour : Fin n → Fin l ⊕ Fin r) :
    G.tensor colour = G.terminalMarkProduct colour * G.stripTerminalMarks.tensor colour := by
  rw [G.tensor_eq_weightedRead,G.stripTerminalMarks.tensor_eq_weightedRead]
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · have matching (i : Fin n) : shoreSide (colour i) = shoreSide (G.ports i) :=
      (typed i).trans (G.typed i).symm
    simp only [weightedRead,ite_eq_left typed]
    have leftRead (v : Fin G.input.graph.val.leftVertices) (x : Fin l) :
        gradedProductTable P.leftFields (G.input.leftMarks v) x *
          pinIndicator (boundaryLeftPin G.ports colour v) x =
        ((boundaryLeftPin G.ports colour v).map
          (gradedProductTable P.leftFields (G.input.leftMarks v))).getD 1 *
        (gradedProductTable P.leftFields (G.stripTerminalMarks.input.leftMarks v) x *
          pinIndicator (boundaryLeftPin G.ports colour v) x) := by
      apply weight_at_pin
      · intro none
        simp only [stripTerminalMarks, retableOnGraph,
          ite_eq_right ((boundaryLeftPin_eq_none_iff G.ports colour matching v).mp none)]
      · intro somePin a
        have terminal := not_not.mp (mt (boundaryLeftPin_eq_none_iff G.ports colour matching v).mpr somePin)
        simp only [stripTerminalMarks,retableOnGraph,ite_eq_left terminal,gradedProductTable_apply,
          List.map_nil,List.prod_nil]
    have rightRead (v : Fin G.input.graph.val.rightVertices) (y : Fin r) :
        gradedProductTable P.rightFields (G.input.rightMarks v) y *
          pinIndicator (boundaryRightPin G.ports colour v) y =
        ((boundaryRightPin G.ports colour v).map
          (gradedProductTable P.rightFields (G.input.rightMarks v))).getD 1 *
        (gradedProductTable P.rightFields (G.stripTerminalMarks.input.rightMarks v) y *
          pinIndicator (boundaryRightPin G.ports colour v) y) := by
      apply weight_at_pin
      · intro none
        simp only [stripTerminalMarks, retableOnGraph,
          ite_eq_right ((boundaryRightPin_eq_none_iff G.ports colour matching v).mp none)]
      · intro somePin b
        have terminal := not_not.mp (mt (boundaryRightPin_eq_none_iff G.ports colour matching v).mpr somePin)
        simp only [stripTerminalMarks,retableOnGraph,ite_eq_left terminal,gradedProductTable_apply,
          List.map_nil,List.prod_nil]
    change _ = G.terminalMarkProduct colour *
      G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) P.block
        (fun v x => gradedProductTable P.leftFields (G.stripTerminalMarks.input.leftMarks v) x *
          pinIndicator (boundaryLeftPin G.ports colour v) x)
        (fun v y => gradedProductTable P.rightFields (G.stripTerminalMarks.input.rightMarks v) y *
          pinIndicator (boundaryRightPin G.ports colour v) y)
    simp only [leftRead,rightRead]
    rw [weightedBaseValue_mul_vertexScalars,G.product_markWeight_at_pins colour]
  · simp [weightedRead,typed]

/-- Multiplication by the field tables selected by a fixed ordered mark word. -/
def terminalMarkLinear (labels : Fin n → Fin P.leftFields.length ⊕ Fin P.rightFields.length) :
    ((Fin n → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin n → Fin l ⊕ Fin r) → P.field.K) where
  toFun f colour := (∏ i, match labels i,colour i with
    | .inl a,.inl x => P.leftFields.get a x
    | .inr b,.inr y => P.rightFields.get b y
    | _,_ => 1) * f colour
  map_add' f g := by funext colour; simp [mul_add]
  map_smul' scalar f := by funext colour; simp [smul_eq_mul,mul_left_comm]

/-- All marked tensor rays at a fixed ordered boundary are finite
exactly when the unmarked ones are, provided each terminal product
is represented among the finite mark tables. Products with zero
coordinates are allowed. -/
theorem finite_rays_iff_unmarked_of_terminalProducts
    (leftFold : ∀ row, ∃ mark : Fin P.leftFields.length,
      P.leftFields.get mark = gradedProductTable P.leftFields row)
    (rightFold : ∀ row, ∃ mark : Fin P.rightFields.length,
      P.rightFields.get mark = gradedProductTable P.rightFields row) :
    (rays R word).Finite ↔ (unmarkedRays R word).Finite := by
  refine ⟨fun finite => finite.subset (unmarkedRays_subset_rays R word),fun finite => ?_⟩
  let marked := {f | ∃ G : ResidueBoundaryGadget R word, G.tensor ≠ 0 ∧ G.tensor = f}
  have same : rays R word = projectiveRay P.field.K '' marked := by
    ext ray
    exact ⟨fun ⟨G,live,reads⟩ => ⟨G.tensor,⟨G,live,rfl⟩,reads⟩,
      fun ⟨_,⟨G,live,rfl⟩,reads⟩ => ⟨G,live,reads⟩⟩
  rw [same]
  apply finite_projectiveRay_of_linear_cover (unmarkedNonzeroTensors R word) marked
    (terminalMarkLinear (P := P)) finite
  rintro _ ⟨G,live,rfl⟩
  let labels (i : Fin n) : Fin P.leftFields.length ⊕ Fin P.rightFields.length :=
    match G.ports i with
    | .inl v => .inl (Classical.choose (leftFold (G.input.leftMarks v)))
    | .inr v => .inr (Classical.choose (rightFold (G.input.rightMarks v)))
  have read : G.tensor = terminalMarkLinear labels G.stripTerminalMarks.tensor := by
    funext colour
    rw [G.tensor_eq_terminalMarkProduct_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rcases port : G.ports i with v | v <;> rcases state : colour i with x | y
    · simpa only [labels,port,state,markWeight_twoSortedStripTerminalMarks] using
        (congrFun (Classical.choose_spec (leftFold (G.input.leftMarks v))) x).symm
    · simp [labels,port,markWeight_twoSortedStripTerminalMarks]
    · simp [labels,port,markWeight_twoSortedStripTerminalMarks]
    · simpa only [labels,port,state,markWeight_twoSortedStripTerminalMarks] using
        (congrFun (Classical.choose_spec (rightFold (G.input.rightMarks v))) y).symm
  have liveStripped : G.stripTerminalMarks.tensor ≠ 0 := fun zero =>
    live (read.trans (by rw [zero,map_zero]))
  exact ⟨labels,G.stripTerminalMarks.tensor,⟨G.stripTerminalMarks,G.stripTerminalMarks_unmarked,
    liveStripped,rfl⟩,congrArg (projectiveRay P.field.K) read⟩

end SymPlGH.TwoSorted.ResidueBoundaryGadget
