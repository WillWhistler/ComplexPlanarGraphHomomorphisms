module

public import SymPlGH.Problem.SplitNeutralJoin
public import SymPlGH.Problem.TwoSorted.TwoSortedPendant
public import SymPlGH.Problem.TwoSorted.TwoSortedTensorValue
public import PlanarHom.GraphParallelSemantics

/-!
# Marked graph joins with neutral edge bundles

The numbered plane join keeps all old sites and adds two unmarked
centres. At an entry period of the interaction, each connector has
weight one. The two new colour sums count the two shore sizes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity (prod_repeatWords)
open scoped BigOperators

variable {L R K : Type} [CommSemiring K]

/-- The neutral join retains exactly the original edge weight product
for each choice of the colours on the old sites. -/
theorem PlaneInput.neutralJoin_edgeProduct
    (N : ℕ) (input : PlaneInput) (A : L → R → K) (neutral : ∀ a b, A a b ^ N = 1)
    (left : Fin (input.val.leftVertices + 1) → L)
    (right : Fin (input.val.rightVertices + 1) → R) :
    let joined := (input.neutralJoin N).val
    (joined.edges.map (joined.edgeWeight A left right)).prod =
      (input.val.edges.map
        (input.val.edgeWeight A (Fin.init left) (Fin.init right))).prod := by
  let joined := (input.neutralJoin N).val
  let factor := joined.edgeWeight A left right
  change (joined.edges.map factor).prod = _
  have neutralFactor (edge : ℕ × ℕ) : factor edge ^ N = 1 := by
    unfold factor GraphCode.edgeWeight
    split
    · exact neutral _ _
    · exact one_pow N
  rw [input.neutralJoin_edges, List.map_append, List.prod_append, prod_repeatWords]
  simp only [neutralFactor, List.map_const', List.prod_replicate, one_pow, mul_one]
  apply congrArg List.prod
  apply List.map_congr_left
  intro edge membership
  have oldBounds := (input.val.valid_iff_mem.mp (Classical.choose input.property)) edge membership
  have newBounds : edge.1 < joined.leftVertices ∧ edge.2 < joined.rightVertices :=
    ⟨Nat.lt_succ_of_lt oldBounds.1, Nat.lt_succ_of_lt oldBounds.2⟩
  simp [factor, GraphCode.edgeWeight, oldBounds, newBounds, Fin.init]
  rfl

/-- Summing a function of the initial segment over all extended words gives the number of colours
    times the sum. -/
theorem sum_init_eq_card_mul {C J : Type*} [Fintype C] [CommSemiring J]
    (n : ℕ) (f : (Fin n → C) → J) :
    (∑ σ : Fin (n + 1) → C, f (Fin.init σ)) = (Fintype.card C : J) * ∑ σ : Fin n → C, f σ := by
  let e : C × (Fin n → C) ≃ (Fin (n + 1) → C) := Fin.snocEquiv (fun _ => C)
  have eInit (pair : C × (Fin n → C)) : Fin.init (e pair) = pair.2 := by
    exact Fin.init_snoc (α := fun _ : Fin (n + 1) => C) pair.1 pair.2
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, eInit, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

variable {l r : ℕ} {P : Presentation l r}

/-- The input joined with a neutral path of a given period. -/
def FieldedInput.neutralJoin (input : FieldedInput P) (period : ℕ) : FieldedInput P where
  graph := input.graph.neutralJoin period
  leftMarks := Fin.snoc input.leftMarks []
  rightMarks := Fin.snoc input.rightMarks []

private theorem uniformEdgeProduct_list (g : GraphCode) (valid : g.Valid)
    (A : L → R → K) (left : Fin g.leftVertices → L) (right : Fin g.rightVertices → R) :
    (∏ e : Fin g.edges.length, A (left ⟨(g.edges.get e).1, (valid e).1⟩)
        (right ⟨(g.edges.get e).2, (valid e).2⟩)) =
      (g.edges.map (g.edgeWeight A left right)).prod := by
  rw [← Fin.prod_univ_fun_getElem g.edges (g.edgeWeight A left right)]
  apply Finset.prod_congr rfl
  intro e _
  change _ = g.edgeWeight A left right (g.edges.get e)
  rw [GraphCode.edgeWeight, dite_eq_left (valid e)]

private theorem sum_with_two_centres {A B J : Type*} [Fintype A] [Fintype B] [CommSemiring J]
    (n m : ℕ) (f : (Fin n → A) → (Fin m → B) → J) :
    (∑ left : Fin (n + 1) → A, ∑ right : Fin (m + 1) → B, f (Fin.init left) (Fin.init right)) =
      (Fintype.card A : J) * (Fintype.card B : J) * ∑ left, ∑ right, f left right := by
  rw [sum_init_eq_card_mul n (fun left => ∑ right : Fin (m + 1) → B, f left (Fin.init right)), mul_assoc]
  apply congrArg ((Fintype.card A : J) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro left _
  exact sum_init_eq_card_mul m (f left)

private def fieldedAssignmentList (P : Presentation l r) (input : FieldedInput P)
    (left : Fin input.graph.val.leftVertices → Fin l)
    (right : Fin input.graph.val.rightVertices → Fin r) : P.field.K :=
  (input.graph.val.edges.map (input.graph.val.edgeWeight P.block left right)).prod *
    (∏ v : Fin input.graph.val.leftVertices,
      ((input.leftMarks v).map (fun label => P.leftFields.get label (left v))).prod) *
    (∏ v : Fin input.graph.val.rightVertices,
      ((input.rightMarks v).map (fun label => P.rightFields.get label (right v))).prod)

private theorem fieldedValue_eq_sum_assignmentList (P : Presentation l r) (input : FieldedInput P) :
    fieldedValue P input = ∑ left, ∑ right, fieldedAssignmentList P input left right := by
  unfold fieldedValue
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro right _
  unfold fieldedAssignmentList
  rw [uniformEdgeProduct_list _ (Classical.choose input.graph.property)]

/-- A neutral join of arbitrary marked components multiplies the
original value by the product of the two colour-set sizes. -/
theorem fieldedValue_neutralJoin (input : FieldedInput P) (period : ℕ)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    fieldedValue P (input.neutralJoin period) =
      (l : P.field.K) * (r : P.field.K) * fieldedValue P input := by
  rw [fieldedValue_eq_sum_assignmentList, fieldedValue_eq_sum_assignmentList]
  have centreSum := sum_with_two_centres input.graph.val.leftVertices
    input.graph.val.rightVertices (fieldedAssignmentList P input)
  simp only [Fintype.card_fin] at centreSum
  rw [← centreSum]
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro right _
  unfold fieldedAssignmentList
  change (Fin (input.graph.val.leftVertices + 1) → Fin l) at left
  change (Fin (input.graph.val.rightVertices + 1) → Fin r) at right
  change ((input.graph.neutralJoin period).val.edges.map
    ((input.graph.neutralJoin period).val.edgeWeight P.block left right)).prod *
    (∏ v : Fin (input.graph.val.leftVertices + 1),
      ((Fin.snoc (α := fun _ => List (Fin P.leftFields.length)) input.leftMarks [] v).map (fun label => P.leftFields.get label (left v))).prod) *
    (∏ v : Fin (input.graph.val.rightVertices + 1),
      ((Fin.snoc (α := fun _ => List (Fin P.rightFields.length)) input.rightMarks [] v).map (fun label => P.rightFields.get label (right v))).prod) = _
  rw [input.graph.neutralJoin_edgeProduct period P.block periodic left right,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.map_nil, List.prod_nil, mul_one, Fin.init]

end SymPlGH.TwoSorted
