module

public import SymPlGH.Problem.TwoSorted.TwoSortedTensorValue
public import SymPlGH.Problem.IsolateWeightTransfer

/-!
# Numbering the shores of a weighted plane graph

The original left vertices precede the original right vertices.
This numbering preserves the vertex weights and each edge occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped BigOperators

variable (input : PlaneInput)

/-- Read a left or right vertex function on the ordinary numbering. -/
def PlaneInput.joinVertexFunction {A : Type*}
    (left : Fin input.val.leftVertices → A) (right : Fin input.val.rightVertices → A)
    (v : Fin input.toOrdinaryInput.val.vertices) : A :=
  Sum.elim left right ((finSumFinEquiv (m := input.val.leftVertices)
    (n := input.val.rightVertices)).symm v)

/-- The joined vertex function reads left vertices from the left function. -/
@[simp] theorem PlaneInput.joinVertexFunction_left {A : Type*}
    (left : Fin input.val.leftVertices → A) (right : Fin input.val.rightVertices → A)
    (v : Fin input.val.leftVertices) :
    input.joinVertexFunction left right (Fin.castAdd input.val.rightVertices v) = left v := by
  simp [PlaneInput.joinVertexFunction]

/-- The joined vertex function reads right vertices from the right function. -/
@[simp] theorem PlaneInput.joinVertexFunction_right {A : Type*}
    (left : Fin input.val.leftVertices → A) (right : Fin input.val.rightVertices → A)
    (v : Fin input.val.rightVertices) :
    input.joinVertexFunction left right (Fin.natAdd input.val.leftVertices v) = right v := by
  simp [PlaneInput.joinVertexFunction]

set_option backward.isDefEq.respectTransparency false in
/-- The list of a joined vertex function is the left values followed by the right values. -/
theorem PlaneInput.ofFn_joinVertexFunction {A : Type*}
    (left : Fin input.val.leftVertices → A) (right : Fin input.val.rightVertices → A) :
    List.ofFn (input.joinVertexFunction left right) = List.ofFn left ++ List.ofFn right := by
  change List.ofFn (n := input.val.leftVertices + input.val.rightVertices) _ = _
  rw [List.ofFn_add]
  simp only [PlaneInput.joinVertexFunction_right]
  congr 1
  apply List.ofFn_inj.mpr
  funext v
  exact input.joinVertexFunction_left left right v

/-- The product of a joined vertex function is the product of the left and right products. -/
theorem PlaneInput.prod_joinVertexFunction {A : Type*} [CommMonoid A]
    (left : Fin input.val.leftVertices → A) (right : Fin input.val.rightVertices → A) :
    (∏ v, input.joinVertexFunction left right v) = (∏ v, left v) * ∏ v, right v := by
  calc
    _ = ∏ v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices, Sum.elim left right v :=
      Fintype.prod_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.prod_sum_type]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The weighted edge table value is the vertex weighted graph sum of the ordinary graph with
    joined vertex weights. -/
theorem weightedEdgeTableValue_eq_ordinary
    {C K : Type} [Fintype C] [CommSemiring K]
    (edge : C → C → K)
    (left : Fin input.val.leftVertices → C → K)
    (right : Fin input.val.rightVertices → C → K) :
    weightedEdgeTableValue input.val (Classical.choose input.property)
        (fun _ => edge) left right =
      SymPlGH.GHStatement.vertexWeightedGraphSum
        (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
        (fun _ => edge) (input.joinVertexFunction left right) := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  let ordinary := input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property)
  let assignments : (Fin input.toOrdinaryInput.val.vertices → C) ≃
      (Fin g.leftVertices → C) × (Fin g.rightVertices → C) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let term (pair : (Fin g.leftVertices → C) × (Fin g.rightVertices → C)) :=
    (∏ e : Fin g.edges.length, edge (pair.1 ⟨(g.edges.get e).1, (h e).1⟩)
      (pair.2 ⟨(g.edges.get e).2, (h e).2⟩)) *
        (∏ v, left v (pair.1 v)) * (∏ v, right v (pair.2 v))
  calc
    _ = ∑ pair, term pair := (Fintype.sum_prod_type term).symm
    _ = _ := by
      symm
      unfold SymPlGH.GHStatement.vertexWeightedGraphSum
      apply Finset.sum_bij (fun assignment _ => assignments assignment)
      · simp only [Finset.mem_univ, implies_true]
      · intro _ _ _ _ equal
        exact assignments.injective equal
      · intro pair _
        exact ⟨assignments.symm pair, by simp only [Finset.mem_univ], assignments.apply_symm_apply pair⟩
      intro assignment _
      have edgeTerm : (∏ e, edge (assignment (ordinary.src e)) (assignment (ordinary.dst e))) =
          ∏ e : Fin g.edges.length, edge
            ((assignments assignment).1 ⟨(g.edges.get e).1, (h e).1⟩)
            ((assignments assignment).2 ⟨(g.edges.get e).2, (h e).2⟩) := by
        refine Fintype.prod_equiv g.edgeEquiv.symm _ _ (fun e => ?_)
        obtain ⟨old, rfl⟩ := g.edgeEquiv.surjective e
        simp only [Equiv.symm_apply_apply]
        have hsrc : ordinary.src (g.edgeEquiv old) = (g.numberedGraph h).src old :=
          g.toOrdinaryCode_src h old
        have hdst : ordinary.dst (g.edgeEquiv old) = (g.numberedGraph h).dst old :=
          g.toOrdinaryCode_dst h old
        rw [hsrc, hdst]
        rfl
      have vertexTerm (v : Fin input.toOrdinaryInput.val.vertices) :
          input.joinVertexFunction left right v (assignment v) =
            input.joinVertexFunction
              (fun w => left w ((assignments assignment).1 w))
              (fun w => right w ((assignments assignment).2 w)) v := by
        let e : Fin g.leftVertices ⊕ Fin g.rightVertices ≃ Fin input.toOrdinaryInput.val.vertices :=
          finSumFinEquiv
        obtain ⟨w, rfl⟩ := e.surjective v
        change Sum.elim left right (e.symm (e w)) (assignment (e w)) =
          Sum.elim (fun u => left u ((assignments assignment).1 u))
            (fun u => right u ((assignments assignment).2 u)) (e.symm (e w))
        rw [e.symm_apply_apply]
        cases w <;> rfl
      change (∏ v, input.joinVertexFunction left right v (assignment v)) *
        (∏ e, edge (assignment (ordinary.src e)) (assignment (ordinary.dst e))) = _
      simp only [vertexTerm, input.prod_joinVertexFunction, edgeTerm, term]
      ac_rfl

end SymPlGH.TwoSorted
