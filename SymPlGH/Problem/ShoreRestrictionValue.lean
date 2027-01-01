module

public import SymPlGH.Problem.ShoreRestrictionSplit

/-!
# Factorization along a closed vertex selection

Each edge and unary weight belongs to one side of the selection.
Splitting both assignment functions gives the product of the values
of the two numbered restrictions, including pinned assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators

private def weightedTerm {L R K : Type*} [CommSemiring K] (g : GraphCode) (valid : g.Valid)
    (A : Fin g.edges.length → L → R → K)
    (U : Fin g.leftVertices → L → K) (V : Fin g.rightVertices → R → K)
    (left : Fin g.leftVertices → L) (right : Fin g.rightVertices → R) : K :=
  (∏ e : Fin g.edges.length, A e
    (left ⟨(g.edges.get e).1, (valid e).1⟩) (right ⟨(g.edges.get e).2, (valid e).2⟩)) *
    (∏ v, U v (left v)) * (∏ v, V v (right v))

private def splitAssignments {A B C : Type*} (coordinates : A ⊕ B ≃ C) (X : Type*) :
    (C → X) ≃ (A → X) × (B → X) :=
  (Equiv.arrowCongr coordinates.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem weightedTerm_componentProduct {L R K : Type*} [CommSemiring K]
    {g : GraphCode} {valid : g.Valid} (S : g.ClosedSelection valid)
    (A : Fin g.edges.length → L → R → K)
    (U : Fin g.leftVertices → L → K) (V : Fin g.rightVertices → R → K)
    (left : Fin g.leftVertices → L) (right : Fin g.rightVertices → R) :
    let x := splitAssignments S.leftSplit L left
    let y := splitAssignments S.rightSplit R right
    weightedTerm g valid A U V left right =
      weightedTerm S.code S.code_valid (fun e => A (S.edgeLift e))
        (fun v => U (S.leftNumbering v).val) (fun v => V (S.rightNumbering v).val) x.1 y.1 *
      weightedTerm S.complement.code S.complement.code_valid (fun e => A (S.complement.edgeLift e))
        (fun v => U (S.complement.leftNumbering v).val) (fun v => V (S.complement.rightNumbering v).val) x.2 y.2 := by
  let x := splitAssignments S.leftSplit L left
  let y := splitAssignments S.rightSplit R right
  have xleft (v : Fin S.code.leftVertices) : x.1 v = left (S.leftNumbering v).val := rfl
  have xright (v : Fin S.complement.code.leftVertices) : x.2 v = left (S.complement.leftNumbering v).val := rfl
  have yleft (v : Fin S.code.rightVertices) : y.1 v = right (S.rightNumbering v).val := rfl
  have yright (v : Fin S.complement.code.rightVertices) : y.2 v = right (S.complement.rightNumbering v).val := rfl
  have edges :
      (∏ e : Fin g.edges.length, A e
        (left ⟨(g.edges.get e).1, (valid e).1⟩) (right ⟨(g.edges.get e).2, (valid e).2⟩)) =
      (∏ e : Fin S.code.edges.length, A (S.edgeLift e)
        (x.1 ⟨(S.code.edges.get e).1, (S.code_valid e).1⟩)
        (y.1 ⟨(S.code.edges.get e).2, (S.code_valid e).2⟩)) *
      ∏ e : Fin S.complement.code.edges.length, A (S.complement.edgeLift e)
        (x.2 ⟨(S.complement.code.edges.get e).1, (S.complement.code_valid e).1⟩)
        (y.2 ⟨(S.complement.code.edges.get e).2, (S.complement.code_valid e).2⟩) := by
    rw [← S.edgeSplit.prod_comp (fun e => A e
      (left ⟨(g.edges.get e).1, (valid e).1⟩) (right ⟨(g.edges.get e).2, (valid e).2⟩)),
      Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro e _
      simp only [S.edgeSplit_inl, xleft, yleft]
      exact congrArg₂ (A (S.edgeLift e)) (congrArg left (S.source_numbering e).symm)
        (congrArg right (S.target_numbering e).symm)
    · apply Finset.prod_congr rfl
      intro e _
      simp only [S.edgeSplit_inr, xright, yright]
      exact congrArg₂ (A (S.complement.edgeLift e)) (congrArg left (S.complement.source_numbering e).symm)
        (congrArg right (S.complement.target_numbering e).symm)
  have left_weights : (∏ v, U v (left v)) =
      (∏ v, U (S.leftNumbering v).val (x.1 v)) *
        ∏ v, U (S.complement.leftNumbering v).val (x.2 v) := by
    rw [← S.leftSplit.prod_comp (fun v => U v (left v)), Fintype.prod_sum_type]
    rfl
  have right_weights : (∏ v, V v (right v)) =
      (∏ v, V (S.rightNumbering v).val (y.1 v)) *
        ∏ v, V (S.complement.rightNumbering v).val (y.2 v) := by
    rw [← S.rightSplit.prod_comp (fun v => V v (right v)), Fintype.prod_sum_type]
    rfl
  dsimp only
  change weightedTerm g valid A U V left right =
    weightedTerm S.code S.code_valid (A ∘ S.edgeLift)
      (fun v => U (S.leftNumbering v).val) (fun v => V (S.rightNumbering v).val) x.1 y.1 *
    weightedTerm S.complement.code S.complement.code_valid (A ∘ S.complement.edgeLift)
      (fun v => U (S.complement.leftNumbering v).val) (fun v => V (S.complement.rightNumbering v).val) x.2 y.2
  unfold weightedTerm
  rw [edges, left_weights, right_weights]
  ac_rfl

/-- All numbered edge and vertex factors separate across a union
of components. The weights may include prescribed boundary colours. -/
theorem GraphCode.ClosedSelection.weightedEdgeTableValue_factor {L R K : Type*}
    [Fintype L] [Fintype R] [CommSemiring K]
    {g : GraphCode} {valid : g.Valid} (S : g.ClosedSelection valid)
    (A : Fin g.edges.length → L → R → K)
    (U : Fin g.leftVertices → L → K) (V : Fin g.rightVertices → R → K) :
    weightedEdgeTableValue g valid A U V =
      weightedEdgeTableValue S.code S.code_valid (A ∘ S.edgeLift)
        (fun v => U (S.leftNumbering v).val) (fun v => V (S.rightNumbering v).val) *
      weightedEdgeTableValue S.complement.code S.complement.code_valid (A ∘ S.complement.edgeLift)
        (fun v => U (S.complement.leftNumbering v).val) (fun v => V (S.complement.rightNumbering v).val) := by
  let first := weightedTerm S.code S.code_valid (A ∘ S.edgeLift)
    (fun v => U (S.leftNumbering v).val) (fun v => V (S.rightNumbering v).val)
  let second := weightedTerm S.complement.code S.complement.code_valid (A ∘ S.complement.edgeLift)
    (fun v => U (S.complement.leftNumbering v).val) (fun v => V (S.complement.rightNumbering v).val)
  change (∑ x, ∑ y, weightedTerm g valid A U V x y) =
    (∑ x, ∑ y, first x y) * (∑ x, ∑ y, second x y)
  calc
    _ = ∑ x : (Fin S.code.leftVertices → L) × (Fin S.complement.code.leftVertices → L),
        ∑ y : (Fin S.code.rightVertices → R) × (Fin S.complement.code.rightVertices → R),
          first x.1 y.1 * second x.2 y.2 := by
      apply Fintype.sum_equiv (splitAssignments S.leftSplit L)
      intro x
      apply Fintype.sum_equiv (splitAssignments S.rightSplit R)
      intro y
      exact weightedTerm_componentProduct S A U V x y
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro left _
      rw [Finset.sum_mul, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro right _
      simp only [Finset.mul_sum]

variable {l r : ℕ} {P : Presentation l r}

/-- Keep the original mark word at every retained site. -/
def FieldedInput.restrictToComponents (input : FieldedInput P)
    (S : input.graph.val.ClosedSelection (Classical.choose input.graph.property)) : FieldedInput P where
  graph := S.planeInput (Classical.choose_spec input.graph.property)
  leftMarks v := input.leftMarks (S.leftNumbering v).val
  rightMarks v := input.rightMarks (S.rightNumbering v).val

/-- The pinned value of a fielded input is the product of the pinned values of its restrictions to
    a closed selection of components and to the complement. -/
theorem FieldedInput.pinnedValue_componentProduct (input : FieldedInput P)
    (S : input.graph.val.ClosedSelection (Classical.choose input.graph.property))
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) :
    input.pinnedValue leftPin rightPin =
      (input.restrictToComponents S).pinnedValue (fun v => leftPin (S.leftNumbering v).val)
        (fun v => rightPin (S.rightNumbering v).val) *
      (input.restrictToComponents S.complement).pinnedValue
        (fun v => leftPin (S.complement.leftNumbering v).val)
        (fun v => rightPin (S.complement.rightNumbering v).val) := by
  unfold FieldedInput.pinnedValue FieldedInput.restrictToComponents
  exact S.weightedEdgeTableValue_factor (fun _ => P.block) _ _

end SymPlGH.TwoSorted
