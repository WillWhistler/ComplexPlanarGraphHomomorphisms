module

public import SymPlGH.Problem.Binary.BinaryLeftOpenResidue

/-!
# Exact values of unmarked binary plane gadgets

Numbering a binary gadget preserves its full pinned value. A parallel
join multiplies these values because each copy has its own private
colour assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.LeftOpenGraph

open PlanarHom
open scoped BigOperators Classical

variable {L R E L' R' E' : Type} [Fintype L] [Fintype R] [Fintype E]
variable {l r : ℕ} {P : Presentation l r}

/-- The partition sum with the two ordered left colours fixed. -/
def value (G : LeftOpenGraph L R E) (P : Presentation l r) (colour : Fin 2 → Fin l) : P.field.K :=
  ∑ x : L → Fin l, ∑ y : R → Fin r,
    ∏ e, P.block (Sum.elim colour x (G.left e)) (y (G.right e))

/-- The value of a parallel composition of left-open graphs is the product of their values. -/
theorem value_parallel [Fintype L'] [Fintype R'] [Fintype E']
    (G : LeftOpenGraph L R E) (H : LeftOpenGraph L' R' E')
    (P : Presentation l r) (colour : Fin 2 → Fin l) :
    (G.parallel H).value P colour = G.value P colour * H.value P colour := by
  have first (x : L → Fin l) (x' : L' → Fin l) (v : Fin 2 ⊕ L) :
      Sum.elim colour (Sum.elim x x') (Sum.map id Sum.inl v) = Sum.elim colour x v := by
    cases v <;> rfl
  have second (x : L → Fin l) (x' : L' → Fin l) (v : Fin 2 ⊕ L') :
      Sum.elim colour (Sum.elim x x') (Sum.map id Sum.inr v) = Sum.elim colour x' v := by
    cases v <;> rfl
  unfold value
  rw [TwoTerminal.sum_colorings_sum]
  simp_rw [TwoTerminal.sum_colorings_sum
    (fun y : R ⊕ R' → Fin r => ∏ e,
      P.block (Sum.elim colour (Sum.elim _ _) ((G.parallel H).left e)) (y ((G.parallel H).right e)))]
  simp only [Fintype.prod_sum_type, parallel, Sum.elim_inl, Sum.elim_inr, first, second]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.mul_sum]

def pinnedRows {n : ℕ} (left : Fin n ≃ Fin 2 ⊕ L) (colour : Fin 2 → Fin l)
    (v : Fin n) : Option (Fin l) :=
  Sum.elim (fun i => some (colour i)) (fun _ => none) (left v)

private def pinWeight (P : Presentation l r) {n : ℕ} (left : Fin n ≃ Fin 2 ⊕ L)
    (colour : Fin 2 → Fin l) (v : Fin n) (c : Fin l) : P.field.K :=
  match left v with
  | .inl i => if c = colour i then 1 else 0
  | .inr _ => 1

private theorem pinProduct (P : Presentation l r) {n : ℕ} (left : Fin n ≃ Fin 2 ⊕ L)
    (colour : Fin 2 → Fin l) (x : Fin 2 ⊕ L → Fin l) :
    (∏ v : Fin n, pinWeight P left colour v (x (left v))) =
      ∏ i : Fin 2, if x (.inl i) = colour i then (1 : P.field.K) else 0 := by
  rw [← left.symm.prod_comp, Fintype.prod_sum_type]
  simp only [pinWeight, Equiv.apply_symm_apply, Finset.prod_const_one, mul_one]

private theorem weightedValue_eq_value (G : LeftOpenGraph L R E) (P : Presentation l r)
    (g : GraphCode) (valid : g.Valid) (left : Fin g.leftVertices ≃ Fin 2 ⊕ L)
    (right : Fin g.rightVertices ≃ R) (edge : Fin g.edges.length ≃ E)
    (leftEnd : ∀ e, left ⟨(g.edges.get e).1, (valid e).1⟩ = G.left (edge e))
    (rightEnd : ∀ e, right ⟨(g.edges.get e).2, (valid e).2⟩ = G.right (edge e))
    (colour : Fin 2 → Fin l) :
    weightedEdgeTableValue g valid (fun _ => P.block) (pinWeight P left colour) (fun _ _ => 1) =
      G.value P colour := by
  let leftAssignment := left.symm.arrowCongr (Equiv.refl (Fin l))
  let rightAssignment := right.symm.arrowCongr (Equiv.refl (Fin r))
  have leftRead (x : Fin 2 ⊕ L → Fin l) (v : Fin g.leftVertices) :
      leftAssignment x v = x (left v) := rfl
  have rightRead (y : R → Fin r) (v : Fin g.rightVertices) :
      rightAssignment y v = y (right v) := rfl
  have edgeProduct (x : Fin 2 ⊕ L → Fin l) (y : R → Fin r) :
      (∏ e : Fin g.edges.length, P.block
        (leftAssignment x ⟨(g.edges.get e).1, (valid e).1⟩)
        (rightAssignment y ⟨(g.edges.get e).2, (valid e).2⟩)) =
      ∏ e : E, P.block (x (G.left e)) (y (G.right e)) := by
    apply Fintype.prod_equiv edge
    intro e
    rw [leftRead, rightRead, leftEnd, rightEnd]
  unfold weightedEdgeTableValue
  simp only [Finset.prod_const_one, mul_one]
  rw [← leftAssignment.sum_comp]
  have contract (x : Fin 2 ⊕ L → Fin l) :
      (∑ y : Fin g.rightVertices → Fin r,
        (∏ e : Fin g.edges.length,
          P.block (leftAssignment x ⟨(g.edges.get e).1, (valid e).1⟩)
            (y ⟨(g.edges.get e).2, (valid e).2⟩)) *
          (∏ v : Fin g.leftVertices, pinWeight P left colour v (leftAssignment x v))) =
       ∑ y : R → Fin r, (∏ e : E, P.block (x (G.left e)) (y (G.right e))) *
         ∏ i : Fin 2, if x (.inl i) = colour i then (1 : P.field.K) else 0 := by
    rw [← rightAssignment.sum_comp]
    apply Finset.sum_congr rfl
    intro y _
    exact congrArg₂ (· * ·) (edgeProduct x y) (pinProduct P left colour x)
  simp only [contract]
  let integrand (x : Fin 2 ⊕ L → Fin l) : P.field.K :=
    ∑ y : R → Fin r, (∏ e : E, P.block (x (G.left e)) (y (G.right e))) *
      ∏ i : Fin 2, if x (.inl i) = colour i then (1 : P.field.K) else 0
  change (∑ x, integrand x) = _
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) L (Fin l)).symm.sum_comp integrand,
    Fintype.sum_prod_type, Finset.sum_eq_single colour]
  · simp [integrand, Equiv.sumArrowEquivProdArrow, value]
  · intro wrong _ h
    obtain ⟨i, different⟩ := Function.ne_iff.mp h
    have zero : (∏ k : Fin 2, if wrong k = colour k then (1 : P.field.K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [different])
    change (∑ x : L → Fin l, ∑ y : R → Fin r,
      (∏ e : E, P.block (Sum.elim wrong x (G.left e)) (y (G.right e))) *
        ∏ k : Fin 2, if wrong k = colour k then (1 : P.field.K) else 0) = 0
    simp only [zero, mul_zero, Finset.sum_const_zero]
  · simp

/-- Reindex an official unmarked pinned sum by its physical vertices
and edge occurrences. -/
theorem pinnedValue_eq_value (G : LeftOpenGraph L R E) (P : Presentation l r)
    (input : PlaneInput) (left : Fin input.val.leftVertices ≃ Fin 2 ⊕ L)
    (right : Fin input.val.rightVertices ≃ R) (edge : Fin input.val.edges.length ≃ E)
    (leftEnd : ∀ e, left ⟨(input.val.edges.get e).1, ((Classical.choose input.property) e).1⟩ =
      G.left (edge e))
    (rightEnd : ∀ e, right ⟨(input.val.edges.get e).2, ((Classical.choose input.property) e).2⟩ =
      G.right (edge e))
    (colour : Fin 2 → Fin l) :
    (noFieldsInput P input).pinnedValue (pinnedRows left colour) (fun _ => none) = G.value P colour := by
  refine (noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P input (pinnedRows left colour)
    (fun _ => none)).trans ?_
  have weights : (fun (v : Fin input.val.leftVertices) (a : Fin l) =>
      match pinnedRows left colour v with
      | none => (1 : P.field.K)
      | some b => if a = b then 1 else 0) = pinWeight P left colour := by
    funext v a
    cases h : left v <;> simp [pinnedRows, pinWeight, h]
  refine (congrArg (fun w => weightedEdgeTableValue input.val (Classical.choose input.property)
    (fun _ => P.block) w (fun _ _ => 1)) weights).trans ?_
  exact G.weightedValue_eq_value P input.val (Classical.choose input.property) left right edge leftEnd
    rightEnd colour

omit [Fintype L] in
private theorem tensor_eq_pinnedRows {palette : ResiduePalette P}
    (G : ResidueBoundaryGadget palette (fun _ : Fin 2 => false))
    (left : Fin G.input.graph.val.leftVertices ≃ Fin 2 ⊕ L)
    (portsEq : ∀ i, G.ports i = Sum.inl (left.symm (.inl i))) (colour : Fin 2 → Fin l) :
    G.tensor (fun i => .inl (colour i)) = G.input.pinnedValue (pinnedRows left colour) (fun _ => none) := by
  apply G.tensor_inl_eq_of_leftPins colour (pinnedRows left colour)
  · intro i v hit
    have read : left v = Sum.inl i := by
      rw [← Sum.inl.inj ((portsEq i).symm.trans hit), Equiv.apply_symm_apply]
    simp [pinnedRows, read]
  · intro v outside
    cases h : left v with
    | inl i =>
      have eq : left.symm (.inl i) = v :=
        (congrArg left.symm h).symm.trans (left.symm_apply_apply v)
      exact (outside ⟨i, (portsEq i).trans (congrArg Sum.inl eq)⟩).elim
    | inr w => simp [pinnedRows, h]

private theorem pinnedValue_of_emptyMarks (input : FieldedInput P)
    (leftEmpty : ∀ v, input.leftMarks v = []) (rightEmpty : ∀ v, input.rightMarks v = [])
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) :
    input.pinnedValue leftPin rightPin = (noFieldsInput P input.graph).pinnedValue leftPin rightPin := by
  rcases input with ⟨graph, left, right⟩
  have left_eq : left = fun _ => [] := funext leftEmpty
  have right_eq : right = fun _ => [] := funext rightEmpty
  subst left
  subst right
  rfl

/-- Reading an original unmarked binary after separating its two
left ports leaves its tensor unchanged at every left assignment. -/
theorem tensor_eq_value_ofCode {palette : ResiduePalette P}
    (G : ResidueBoundaryGadget palette (fun _ : Fin 2 => false))
    (left : Fin G.input.graph.val.leftVertices ≃ Fin 2 ⊕ L)
    (portsEq : ∀ i, G.ports i = Sum.inl (left.symm (.inl i)))
    (leftEmpty : ∀ v, G.input.leftMarks v = []) (rightEmpty : ∀ v, G.input.rightMarks v = [])
    (colour : Fin 2 → Fin l) :
    G.tensor (fun i => .inl (colour i)) =
      (ofCode G.input.graph.val (Classical.choose G.input.graph.property) left).value P colour := by
  refine (tensor_eq_pinnedRows G left portsEq colour).trans ?_
  refine (pinnedValue_of_emptyMarks G.input leftEmpty rightEmpty _ _).trans ?_
  exact pinnedValue_eq_value _ P G.input.graph left (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) colour

/-- The numbered residue gadget reads the same binary as the
abstract finite incidence presentation. -/
theorem residueGadget_tensor (G : LeftOpenGraph L R E) (palette : ResiduePalette P)
    (drawing : TwoTerminal.StripDrawing G.twoTerminal)
    (neutral : G.Neutral palette.leftOrder palette.rightOrder) (colour : Fin 2 → Fin l) :
    (G.residueGadget palette drawing neutral).tensor (fun i => .inl (colour i)) = G.value P colour := by
  let H := G.residueGadget palette drawing neutral
  let left := (leftNumber L).symm
  let right := (Fintype.equivFin R).symm
  let edge := G.edgeNumber.symm
  refine (tensor_eq_pinnedRows H left (fun _ => rfl) colour).trans ?_
  apply G.pinnedValue_eq_value P (G.planeInput drawing) left right edge _ _ colour
  · intro e
    obtain ⟨f, rfl⟩ := G.edgeNumber.surjective e
    calc
      _ = left (G.endNumbers f).1 := congrArg left (G.code_left_at f)
      _ = G.left f := (leftNumber L).symm_apply_apply _
      _ = _ := (congrArg G.left (G.edgeNumber.symm_apply_apply f)).symm
  · intro e
    obtain ⟨f, rfl⟩ := G.edgeNumber.surjective e
    calc
      _ = right (G.endNumbers f).2 := congrArg right (G.code_right_at f)
      _ = G.right f := (Fintype.equivFin R).symm_apply_apply _
      _ = _ := (congrArg G.right (G.edgeNumber.symm_apply_apply f)).symm

end SymPlGH.TwoSorted.LeftOpenGraph
