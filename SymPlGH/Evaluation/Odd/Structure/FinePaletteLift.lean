module

public import SymPlGH.Evaluation.Odd.Structure.FinePaletteMarks

/-!
# The local bank inside the bank of a fine palette carrying the original marks (Lemma 15.16)

Lemma 15.16 (the fine palette of a support pair) and Lemma 15.16 (the
density step at the neutral two-copy word, read in the fine palette).

Let `X` be a fine palette carrying the original marks of a palette `R` (`SupportFinePalette.MarkLabels`): every original
mark is a label with the same table and grade, and every grade reducing to zero modulo the orders of `R` carries a label
with the constant table one. An original operator at the reductions of prescribed fine currents becomes a fine operator
at those currents with the same table. It keeps its graph and ordered ports, and every mark is read as its label. At
each vertex one constant mark is appended, of grade `b_x − a_x`, where `b_x` is the degree minus the grades of the marks
and `a_x` is zero at a private vertex, the negative input current at an input and the output current at an output. The
original law at a private vertex and the two port equations say exactly that `b_x − a_x` reduces to zero, and the new
current is `a_x`.

* `leftBase`, `liftInput`, `liftInput_leftCurrent`, `liftInput_pinnedValue`: the lifted input of an original input, its
  currents, and its value at the embedding at every pin assignment;
* `liftGadget`, `liftGadget_tensor`, `liftGadget_portCurrent_left`: the lifted gadget, legal at the fine palette when
  every interior target vanishes and every correction reduces to zero, with the original tensor at the embedding;
* `portTarget`, `operatorTargetL`, `portCurrent_left`, `liftOperator`, `liftOperator_table`: the lift of an original
  operator at the reduced currents, with the same table at the embedding;
* `bank_subset`: **the local bank at the reduced currents lies in the fine bank at the prescribed currents**, with the
  same charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical

namespace SupportFinePalette

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
  {P : Presentation q q} (R : ResiduePalette P)

/-- The current of a left vertex of an original input before the constant mark, read modulo the fine order:
its degree minus the grades of its marks. -/
def leftBase (input : FieldedInput P) (v : Fin input.graph.val.leftVertices) : ZMod X.palette.leftOrder :=
  (input.graph.val.leftDegree v : ZMod X.palette.leftOrder) - (((input.leftMarks v).map R.left_grade).sum : ℕ)

/-- The current of a right vertex of an original input before the constant mark, read modulo the fine order:
its degree minus the grades of its marks. -/
def rightBase (input : FieldedInput P) (v : Fin input.graph.val.rightVertices) : ZMod X.palette.rightOrder :=
  (input.graph.val.rightDegree v : ZMod X.palette.rightOrder) - (((input.rightMarks v).map R.right_grade).sum : ℕ)

/-- The reduction of the base current of a left vertex is its original current. -/
theorem castHom_leftBase (hl : R.leftOrder ∣ X.palette.leftOrder) (input : FieldedInput P)
    (v : Fin input.graph.val.leftVertices) :
    ZMod.castHom hl (ZMod R.leftOrder) (X.leftBase R input v) =
      (input.graph.val.leftDegree v : ZMod R.leftOrder) - (((input.leftMarks v).map R.left_grade).sum : ℕ) := by
  unfold leftBase
  rw [map_sub, map_natCast, map_natCast]

/-- The reduction of the base current of a right vertex is its original current. -/
theorem castHom_rightBase (hr : R.rightOrder ∣ X.palette.rightOrder) (input : FieldedInput P)
    (v : Fin input.graph.val.rightVertices) :
    ZMod.castHom hr (ZMod R.rightOrder) (X.rightBase R input v) =
      (input.graph.val.rightDegree v : ZMod R.rightOrder) - (((input.rightMarks v).map R.right_grade).sum : ℕ) := by
  unfold rightBase
  rw [map_sub, map_natCast, map_natCast]

end SupportFinePalette

namespace SupportFinePalette.MarkLabels

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {P : Presentation q q} {R : ResiduePalette P} {hl : R.leftOrder ∣ X.palette.leftOrder}
  {hr : R.rightOrder ∣ X.palette.rightOrder} (Lb : X.MarkLabels R hl hr)

/-- **The fine input of an original input** (Lemma 15.16): the same graph, every original mark read as its label,
and at every vertex one constant mark of grade `base − target`. -/
def liftInput (input : FieldedInput P) (targetL : Fin input.graph.val.leftVertices → ZMod X.palette.leftOrder)
    (targetR : Fin input.graph.val.rightVertices → ZMod X.palette.rightOrder) : FieldedInput X.presentation where
  graph := input.graph
  leftMarks v := (input.leftMarks v).map Lb.leftMark ++ [Lb.leftConst (X.leftBase R input v - targetL v)]
  rightMarks v := (input.rightMarks v).map Lb.rightMark ++ [Lb.rightConst (X.rightBase R input v - targetR v)]

/-- The left grades of the lifted marks of a list sum to the sum of the original left grades. -/
theorem leftMarks_grade_sum (marks : List (Fin P.leftFields.length)) :
    ((marks.map Lb.leftMark).map X.palette.left_grade).sum = (marks.map R.left_grade).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun m _ => Lb.leftMark_grade m)

/-- The right grades of the lifted marks of a list sum to the sum of the original right grades. -/
theorem rightMarks_grade_sum (marks : List (Fin P.rightFields.length)) :
    ((marks.map Lb.rightMark).map X.palette.right_grade).sum = (marks.map R.right_grade).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun m _ => Lb.rightMark_grade m)

/-- The left current of a lifted vertex is its target when the correction reduces to zero. -/
theorem liftInput_leftCurrent (input : FieldedInput P) (targetL targetR) (v : Fin input.graph.val.leftVertices)
    (kernel : ZMod.castHom hl (ZMod R.leftOrder) (X.leftBase R input v - targetL v) = 0) :
    (input.graph.val.leftDegree v : ZMod X.palette.leftOrder) -
        ((((Lb.liftInput input targetL targetR).leftMarks v).map X.palette.left_grade).sum : ℕ) = targetL v := by
  have marks : (Lb.liftInput input targetL targetR).leftMarks v =
      (input.leftMarks v).map Lb.leftMark ++ [Lb.leftConst (X.leftBase R input v - targetL v)] := rfl
  rw [marks, List.map_append, List.sum_append, Lb.leftMarks_grade_sum, Nat.cast_add, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Lb.leftConst_grade _ kernel]
  unfold leftBase
  ring

/-- The right current of a lifted vertex is its target when the correction reduces to zero. -/
theorem liftInput_rightCurrent (input : FieldedInput P) (targetL targetR) (v : Fin input.graph.val.rightVertices)
    (kernel : ZMod.castHom hr (ZMod R.rightOrder) (X.rightBase R input v - targetR v) = 0) :
    (input.graph.val.rightDegree v : ZMod X.palette.rightOrder) -
        ((((Lb.liftInput input targetL targetR).rightMarks v).map X.palette.right_grade).sum : ℕ) = targetR v := by
  have marks : (Lb.liftInput input targetL targetR).rightMarks v =
      (input.rightMarks v).map Lb.rightMark ++ [Lb.rightConst (X.rightBase R input v - targetR v)] := rfl
  rw [marks, List.map_append, List.sum_append, Lb.rightMarks_grade_sum, Nat.cast_add, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Lb.rightConst_grade _ kernel]
  unfold rightBase
  ring


private theorem mark_weight_read (fields : List (Fin q → X.presentation.field.K))
    (fields₀ : List (Fin q → P.field.K)) (map : Fin fields₀.length → Fin fields.length) (const : Fin fields.length)
    (read : ∀ i a, X.presentation.field.complexEmbedding (fields.get (map i) a) =
      P.field.complexEmbedding (fields₀.get i a))
    (readConst : ∀ a, X.presentation.field.complexEmbedding (fields.get const a) = 1)
    (marks : List (Fin fields₀.length)) (pin : Option (Fin q)) (colour : Fin q) :
    X.presentation.field.complexEmbedding (pinnedMarkWeight fields.get (marks.map map ++ [const]) pin colour) =
      P.field.complexEmbedding (pinnedMarkWeight fields₀.get marks pin colour) := by
  unfold pinnedMarkWeight
  split_ifs
  · simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, map_mul, map_list_prod, Function.comp_def, readConst, read]
  · rw [map_zero, map_zero]

/-- **The lifted input has the original value at the embedding**, at every pin assignment. -/
theorem liftInput_pinnedValue (input : FieldedInput P) (targetL targetR)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin q))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin q)) :
    X.presentation.field.complexEmbedding ((Lb.liftInput input targetL targetR).pinnedValue leftPin rightPin) =
      P.field.complexEmbedding (input.pinnedValue leftPin rightPin) := by
  simp only [FieldedInput.pinnedValue, liftInput, weightedEdgeTableValue, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun right _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    exact Lb.block _ _
  · refine Finset.prod_congr rfl fun v _ => ?_
    exact mark_weight_read _ _ Lb.leftMark _ Lb.leftMark_read (Lb.leftConst_read _) _ _ _
  · refine Finset.prod_congr rfl fun v _ => ?_
    exact mark_weight_read _ _ Lb.rightMark _ Lb.rightMark_read (Lb.rightConst_read _) _ _ _

section Gadget

variable {n : ℕ} {word : Fin n → Bool} (G₀ : ResidueBoundaryGadget R word)
  (targetL : Fin G₀.input.graph.val.leftVertices → ZMod X.palette.leftOrder)
  (targetR : Fin G₀.input.graph.val.rightVertices → ZMod X.palette.rightOrder)

/-- **The lift of an original gadget** (Lemma 15.16): the lifted input on the same ordered ports, legal at the fine
palette when every interior target is zero and every correction reduces to zero. -/
def liftGadget
    (kernelL : ∀ v, ZMod.castHom hl (ZMod R.leftOrder) (X.leftBase R G₀.input v - targetL v) = 0)
    (kernelR : ∀ v, ZMod.castHom hr (ZMod R.rightOrder) (X.rightBase R G₀.input v - targetR v) = 0)
    (interiorL : ∀ v, Sum.inl v ∉ Set.range G₀.ports → targetL v = 0)
    (interiorR : ∀ v, Sum.inr v ∉ Set.range G₀.ports → targetR v = 0) :
    ResidueBoundaryGadget X.palette word where
  input := Lb.liftInput G₀.input targetL targetR
  ports := G₀.ports
  typed := G₀.typed
  ordered := G₀.ordered
  legal := by
    refine ⟨fun v off => ?_, fun v off => ?_⟩
    · have current := Lb.liftInput_leftCurrent G₀.input targetL targetR v (kernelL v)
      rw [interiorL v off, sub_eq_zero] at current
      exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp current).symm
    · have current := Lb.liftInput_rightCurrent G₀.input targetL targetR v (kernelR v)
      rw [interiorR v off, sub_eq_zero] at current
      exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp current).symm

variable {G₀ targetL targetR}
variable (kernelL : ∀ v, ZMod.castHom hl (ZMod R.leftOrder) (X.leftBase R G₀.input v - targetL v) = 0)
  (kernelR : ∀ v, ZMod.castHom hr (ZMod R.rightOrder) (X.rightBase R G₀.input v - targetR v) = 0)
  (interiorL : ∀ v, Sum.inl v ∉ Set.range G₀.ports → targetL v = 0)
  (interiorR : ∀ v, Sum.inr v ∉ Set.range G₀.ports → targetR v = 0)

/-- **The lifted gadget has the original tensor at the embedding.** -/
theorem liftGadget_tensor (colour : Fin n → Fin q ⊕ Fin q) :
    X.presentation.field.complexEmbedding
        ((Lb.liftGadget G₀ targetL targetR kernelL kernelR interiorL interiorR).tensor colour) =
      P.field.complexEmbedding (G₀.tensor colour) := by
  unfold ResidueBoundaryGadget.tensor
  split_ifs
  · exact Lb.liftInput_pinnedValue G₀.input targetL targetR _ _
  · rw [map_zero, map_zero]

/-- The port currents of the lifted gadget on the left shore are the targets. -/
theorem liftGadget_portCurrent_left (k : Fin n) (v : Fin G₀.input.graph.val.leftVertices)
    (hk : G₀.ports k = Sum.inl v) :
    ((Lb.liftGadget G₀ targetL targetR kernelL kernelR interiorL interiorR).portCurrent k).1 = targetL v := by
  show (X.palette.vertexCurrent (Lb.liftInput G₀.input targetL targetR) (G₀.ports k)).1 = targetL v
  rw [hk]
  exact Lb.liftInput_leftCurrent G₀.input targetL targetR v (kernelL v)

/-- The port currents of the lifted gadget on the right shore are the targets. -/
theorem liftGadget_portCurrent_right (k : Fin n) (v : Fin G₀.input.graph.val.rightVertices)
    (hk : G₀.ports k = Sum.inr v) :
    ((Lb.liftGadget G₀ targetL targetR kernelL kernelR interiorL interiorR).portCurrent k).2 = targetR v := by
  show (X.palette.vertexCurrent (Lb.liftInput G₀.input targetL targetR) (G₀.ports k)).2 = targetR v
  rw [hk]
  exact Lb.liftInput_rightCurrent G₀.input targetL targetR v (kernelR v)

end Gadget

section Operator

variable {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
  (p : Fin a → X.palette.PortCurrent) (p' : Fin b → X.palette.PortCurrent)

/-- The prescribed current at the ports of an operator: the negative of the input current at an input, the
output current at an output (`MarkedRectangularOperator.entry`, `.exit`). -/
def portTarget : Fin (a + b) → X.palette.PortCurrent :=
  Fin.addCases (fun i => -p i.rev) p'

variable (G₀ : MarkedRectangularOperator R u v
    (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p i).1, ZMod.castHom hr (ZMod R.rightOrder) (p i).2))
    (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p' i).1, ZMod.castHom hr (ZMod R.rightOrder) (p' i).2)))

/-- The target current of a left vertex of an operator: the prescribed current at a port, zero inside. -/
def operatorTargetL (x : Fin G₀.gadget.input.graph.val.leftVertices) : ZMod X.palette.leftOrder :=
  if h : ∃ k, G₀.gadget.ports k = Sum.inl x then (portTarget p p' (Classical.choose h)).1 else 0

/-- The target current of a right vertex of an operator: the prescribed current at a port, zero inside. -/
def operatorTargetR (x : Fin G₀.gadget.input.graph.val.rightVertices) : ZMod X.palette.rightOrder :=
  if h : ∃ k, G₀.gadget.ports k = Sum.inr x then (portTarget p p' (Classical.choose h)).2 else 0

/-- At a left port vertex, the left operator target is the port target. -/
theorem operatorTargetL_port {k : Fin (a + b)} {x : Fin G₀.gadget.input.graph.val.leftVertices}
    (hk : G₀.gadget.ports k = Sum.inl x) : operatorTargetL p p' G₀ x = (portTarget p p' k).1 := by
  have h : ∃ k, G₀.gadget.ports k = Sum.inl x := ⟨k, hk⟩
  unfold operatorTargetL
  rw [dite_eq_left h, G₀.gadget.ports.injective ((Classical.choose_spec h).trans hk.symm)]

/-- At a right port vertex, the right operator target is the port target. -/
theorem operatorTargetR_port {k : Fin (a + b)} {x : Fin G₀.gadget.input.graph.val.rightVertices}
    (hk : G₀.gadget.ports k = Sum.inr x) : operatorTargetR p p' G₀ x = (portTarget p p' k).2 := by
  have h : ∃ k, G₀.gadget.ports k = Sum.inr x := ⟨k, hk⟩
  unfold operatorTargetR
  rw [dite_eq_left h, G₀.gadget.ports.injective ((Classical.choose_spec h).trans hk.symm)]

/-- The shore of a port of an operator is the letter of its contour. -/
private theorem port_side (k : Fin (a + b)) :
    shoreSide (G₀.gadget.ports k) = operatorContour u v k := G₀.gadget.typed k

/-- **The original port currents are the reductions of the prescribed ones** on the tested coordinate. -/
theorem portCurrent_left {k : Fin (a + b)} {x : Fin G₀.gadget.input.graph.val.leftVertices}
    (hk : G₀.gadget.ports k = Sum.inl x) :
    (G₀.gadget.portCurrent k).1 = ZMod.castHom hl (ZMod R.leftOrder) (portTarget p p' k).1 := by
  have side := port_side p p' G₀ k
  rw [hk] at side
  induction k using Fin.addCases with
  | left i' =>
    have hu : u i'.rev = false := by simpa [operatorContour, shoreSide] using side.symm
    have entry := G₀.entry i'.rev
    rw [Fin.rev_rev] at entry
    unfold ResiduePalette.CurrentNeutral at entry
    rw [hu] at entry
    simp only [Bool.false_eq_true, ite_false, Prod.fst_add] at entry
    simp only [portTarget, Fin.addCases_left, Prod.fst_neg, map_neg]
    exact eq_neg_of_add_eq_zero_left entry
  | right j =>
    have hv : v j = false := by simpa [operatorContour, shoreSide] using side.symm
    have exit := G₀.exit j
    unfold ResiduePalette.CurrentNeutral at exit
    rw [hv] at exit
    simp only [Bool.false_eq_true, ite_false, Prod.fst_sub] at exit
    simp only [portTarget, Fin.addCases_right]
    exact sub_eq_zero.mp exit

/-- **The original port currents are the reductions of the prescribed ones** on the tested coordinate. -/
theorem portCurrent_right {k : Fin (a + b)} {x : Fin G₀.gadget.input.graph.val.rightVertices}
    (hk : G₀.gadget.ports k = Sum.inr x) :
    (G₀.gadget.portCurrent k).2 = ZMod.castHom hr (ZMod R.rightOrder) (portTarget p p' k).2 := by
  have side := port_side p p' G₀ k
  rw [hk] at side
  induction k using Fin.addCases with
  | left i' =>
    have hu : u i'.rev = true := by simpa [operatorContour, shoreSide] using side.symm
    have entry := G₀.entry i'.rev
    rw [Fin.rev_rev] at entry
    unfold ResiduePalette.CurrentNeutral at entry
    rw [hu] at entry
    simp only [ite_true, Prod.snd_add] at entry
    simp only [portTarget, Fin.addCases_left, Prod.snd_neg, map_neg]
    exact eq_neg_of_add_eq_zero_left entry
  | right j =>
    have hv : v j = true := by simpa [operatorContour, shoreSide] using side.symm
    have exit := G₀.exit j
    unfold ResiduePalette.CurrentNeutral at exit
    rw [hv] at exit
    simp only [ite_true, Prod.snd_sub] at exit
    simp only [portTarget, Fin.addCases_right]
    exact sub_eq_zero.mp exit

/-- The difference of the left base current and the left operator target vanishes modulo the left
    order. -/
theorem operator_kernelL (x : Fin G₀.gadget.input.graph.val.leftVertices) :
    ZMod.castHom hl (ZMod R.leftOrder) (X.leftBase R G₀.gadget.input x - operatorTargetL p p' G₀ x) = 0 := by
  rw [map_sub, X.castHom_leftBase R hl, sub_eq_zero]
  by_cases h : ∃ k, G₀.gadget.ports k = Sum.inl x
  · obtain ⟨k, hk⟩ := h
    rw [operatorTargetL_port p p' G₀ hk, ← portCurrent_left p p' G₀ hk]
    unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    rw [hk]
    rfl
  · have off : Sum.inl x ∉ Set.range G₀.gadget.ports := fun ⟨k, hk⟩ => h ⟨k, hk⟩
    unfold operatorTargetL
    rw [dite_eq_right h, map_zero, sub_eq_zero]
    exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (G₀.gadget.legal.1 x off)).symm

/-- The difference of the right base current and the right operator target vanishes modulo the
    right order. -/
theorem operator_kernelR (x : Fin G₀.gadget.input.graph.val.rightVertices) :
    ZMod.castHom hr (ZMod R.rightOrder) (X.rightBase R G₀.gadget.input x - operatorTargetR p p' G₀ x) = 0 := by
  rw [map_sub, X.castHom_rightBase R hr, sub_eq_zero]
  by_cases h : ∃ k, G₀.gadget.ports k = Sum.inr x
  · obtain ⟨k, hk⟩ := h
    rw [operatorTargetR_port p p' G₀ hk, ← portCurrent_right p p' G₀ hk]
    unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    rw [hk]
    rfl
  · have off : Sum.inr x ∉ Set.range G₀.gadget.ports := fun ⟨k, hk⟩ => h ⟨k, hk⟩
    unfold operatorTargetR
    rw [dite_eq_right h, map_zero, sub_eq_zero]
    exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (G₀.gadget.legal.2 x off)).symm

/-- The left operator target vanishes at interior vertices. -/
theorem operator_interiorL (x : Fin G₀.gadget.input.graph.val.leftVertices)
    (off : Sum.inl x ∉ Set.range G₀.gadget.ports) : operatorTargetL p p' G₀ x = 0 := by
  unfold operatorTargetL
  rw [dite_eq_right fun ⟨k, hk⟩ => off ⟨k, hk⟩]

/-- The right operator target vanishes at interior vertices. -/
theorem operator_interiorR (x : Fin G₀.gadget.input.graph.val.rightVertices)
    (off : Sum.inr x ∉ Set.range G₀.gadget.ports) : operatorTargetR p p' G₀ x = 0 := by
  unfold operatorTargetR
  rw [dite_eq_right fun ⟨k, hk⟩ => off ⟨k, hk⟩]

/-- The lifted gadget of an operator. -/
abbrev operatorGadget : ResidueBoundaryGadget X.palette (operatorContour u v) :=
  Lb.liftGadget G₀.gadget (operatorTargetL p p' G₀) (operatorTargetR p p' G₀) (operator_kernelL p p' G₀)
    (operator_kernelR p p' G₀) (operator_interiorL p p' G₀) (operator_interiorR p p' G₀)

/-- The lifted gadget carries the prescribed current at every port, on the tested coordinate. -/
theorem operatorGadget_neutral (k : Fin (a + b)) (c : X.palette.PortCurrent)
    (tested : X.palette.CurrentNeutral (operatorContour u v k) (portTarget p p' k + c)) :
    X.palette.CurrentNeutral (operatorContour u v k) ((Lb.operatorGadget p p' G₀).portCurrent k + c) := by
  have side := G₀.gadget.typed k
  unfold ResiduePalette.CurrentNeutral at tested ⊢
  rcases hk : G₀.gadget.ports k with x | x
  · rw [hk] at side
    rw [← side] at tested ⊢
    simp only [shoreSide, Sum.elim_inl, Bool.false_eq_true, ite_false, Prod.fst_add] at tested ⊢
    rw [Lb.liftGadget_portCurrent_left _ _ _ _ k x hk, operatorTargetL_port p p' G₀ hk]
    exact tested
  · rw [hk] at side
    rw [← side] at tested ⊢
    simp only [shoreSide, Sum.elim_inr, ite_true, Prod.snd_add] at tested ⊢
    rw [Lb.liftGadget_portCurrent_right _ _ _ _ k x hk, operatorTargetR_port p p' G₀ hk]
    exact tested

/-- **The lift of an original operator at the reduced currents** (Lemma 15.16): an operator of the fine palette at
the prescribed currents with the same graph, ports and marks, each mark read as its label, and one constant
mark at each vertex. -/
def liftOperator : MarkedRectangularOperator X.palette u v p p' where
  gadget := Lb.operatorGadget p p' G₀
  entry i := by
    have h := Lb.operatorGadget_neutral p p' G₀ (Fin.castAdd b i.rev) (p i) (by
      simp [ResiduePalette.CurrentNeutral, portTarget])
    have side : operatorContour u v (Fin.castAdd b i.rev) = u i := by
      simp [operatorContour, Fin.append_left, Fin.rev_rev]
    rwa [side] at h
  exit j := by
    have h := Lb.operatorGadget_neutral p p' G₀ (Fin.natAdd a j) (-p' j) (by
      simp [ResiduePalette.CurrentNeutral, portTarget])
    have side : operatorContour u v (Fin.natAdd a j) = v j := by
      simp [operatorContour, Fin.append_right]
    rw [side, ← sub_eq_add_neg] at h
    exact h

/-- **The lifted operator has the original table at the embedding.** -/
theorem liftOperator_table (y : Fin b → Fin q ⊕ Fin q) (x : Fin a → Fin q ⊕ Fin q) :
    X.presentation.field.complexEmbedding ((Lb.liftOperator p p' G₀).table y x) =
      P.field.complexEmbedding (G₀.table y x) :=
  Lb.liftGadget_tensor (operator_kernelL p p' G₀) (operator_kernelR p p' G₀) (operator_interiorL p p' G₀)
    (operator_interiorR p p' G₀) (operatorContour x y)

end Operator

include Lb in
/-- **The reverse inclusion of the banks** (Lemma 15.16): every member of the bank of the original palette at the
reduced currents is a member of the bank of the fine palette at the prescribed currents, with the same charts. -/
theorem bank_subset {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → X.palette.PortCurrent} {p' : Fin b → X.palette.PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ} {M : Matrix Z Y ℂ}
    (h : M ∈ R.currentCodeMapBank u v
      (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p i).1, ZMod.castHom hr (ZMod R.rightOrder) (p i).2))
      (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p' i).1, ZMod.castHom hr (ZMod R.rightOrder) (p' i).2)) J K) :
    M ∈ X.palette.currentCodeMapBank u v p p' J K := by
  obtain ⟨G₀, s₀, hs₀, table⟩ := h
  obtain ⟨s, hs⟩ := Lb.scalar s₀
  refine ⟨Lb.liftOperator p p' G₀, s, fun zero => hs₀ ?_, ?_⟩
  · rw [zero, map_zero] at hs
    exact (map_eq_zero_iff _ P.field.complexEmbedding.injective).mp hs.symm
  · ext y x
    rw [Matrix.map_apply, Lb.liftOperator_table, hs]
    exact congrFun (congrFun table y) x

end SupportFinePalette.MarkLabels

end SymPlGH.TwoSorted
