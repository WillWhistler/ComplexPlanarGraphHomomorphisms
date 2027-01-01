module

public import SymPlGH.Problem.ProductPendantDrawing
public import SymPlGH.Problem.WeightedRootedAttachment
public import PlanarHom.RankOne

/-!
# Degrees and rooted weight of the mark pendant

The numbered macro reads a class colour at its root and one mark at
the clone. The two middle vertices read unit fields on the opposite
shore. The degree counts retain each edge occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ProductPendant

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

abbrev ProductPendantGraphRead.Site := Fin 1 ⊕ Fin 2
open ProductPendantGraphRead

/-- Degree of the root, the clone, and the two middle vertices. -/
def siteDegree (period front : ℕ) : PUnit ⊕ Site → ℕ
  | .inl _ => 1 + front
  | .inr (.inl _) => period - 1 + (period - front)
  | .inr (.inr _) => period

/-- The same degree formula applies with either edge orientation. -/
theorem rooted_degrees {period front : ℕ} (positive : 0 < period) (bound : front ≤ period)
    (v : PUnit ⊕ Site) :
    (rooted positive bound).toLeftRootedGraph.degree v = siteDegree period front v ∧
    (rooted positive bound).toRightRootedGraph.degree v = siteDegree period front v := by
  have left : (rooted positive bound).toLeftRootedGraph.degree v = siteDegree period front v := by
    simp only [MultiGraph.degree, Finset.card_filter]
    rw [← (edgeEquiv positive bound).sum_comp, ← (edgeEquiv positive bound).sum_comp]
    simp only [Fintype.sum_sum_type, RootedBipartiteMacro.toLeftRootedGraph,
      macro_sameEnd, macro_oppositeEnd, sameEnd, oppositeEnd]
    rcases v with (u | i | j)
    · cases u
      simp [siteDegree, Finset.sum_const]
    · fin_cases i
      simp [siteDegree, Finset.sum_const]
    · fin_cases j <;> simp [siteDegree, Finset.sum_const] <;> omega
  exact ⟨left, (degree_reverse (rooted positive bound).toLeftRootedGraph v).trans left⟩

section Values

variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

/-- The grafted clone and the opposite-shore junctions read their
own fields on their declared domains. -/
def privateField (weight : X → K) : Site → X ⊕ Y → K
  | .inl _ => Sum.elim weight (fun _ => 0)
  | .inr _ => Sum.elim (fun _ => 0) (fun _ => 1)

private def choiceEquiv (C : Type) : (Site → C) ≃ C × (C × C) :=
  (Equiv.sumArrowEquivProdArrow (Fin 1) (Fin 2) C).trans
    ((Equiv.funUnique (Fin 1) C).prodCongr (finTwoArrowEquiv C))

private theorem choiceEquiv_read {C : Type} (c : C × (C × C)) :
    (∀ i, (choiceEquiv C).symm c (.inl i) = c.1) ∧
    (choiceEquiv C).symm c (.inr 0) = c.2.1 ∧
    (choiceEquiv C).symm c (.inr 1) = c.2.2 := by
  exact ⟨fun _ => rfl, rfl, rfl⟩

private theorem edgeProduct_eq {C : Type} {period front : ℕ}
    (positive : 0 < period) (bound : front ≤ period)
    (kernel : C → C → K) (old new h k : C) :
    (∏ e, kernel
      (Sum.elim (fun _ => old) ((choiceEquiv C).symm (new, h, k))
        ((rooted positive bound).toLeftRootedGraph.src e))
      (Sum.elim (fun _ => old) ((choiceEquiv C).symm (new, h, k))
        ((rooted positive bound).toLeftRootedGraph.dst e))) =
      kernel old h * kernel new h ^ (period - 1) *
        (kernel old k ^ front * kernel new k ^ (period - front)) := by
  rw [← (edgeEquiv positive bound).prod_comp]
  simp only [Fintype.prod_sum_type, RootedBipartiteMacro.toLeftRootedGraph, macro_sameEnd,
    macro_oppositeEnd, sameEnd, oppositeEnd, Sum.elim_inl, Sum.elim_inr]
  change (∏ _ : Fin 1, kernel old h) * (∏ _ : Fin (period - 1), kernel new h) *
      ((∏ _ : Fin front, kernel old k) * (∏ _ : Fin (period - front), kernel new k)) = _
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The two paths have independent middle colour sums. -/
theorem rootedWeightedValue_eq_paths {period front : ℕ}
    (positive : 0 < period) (bound : front ≤ period)
    (kernel : (X ⊕ Y) → (X ⊕ Y) → K)
    (A : X → Y → K) (read : ∀ x y, kernel (.inl x) (.inr y) = A x y)
    (weight : X → K) (root : X) :
    rootedWeightedValue (rooted positive bound).toLeftRootedGraph kernel
        (privateField weight) (.inl root) =
      ∑ clone, weight clone * bundledPathTable A 1 (period-1) root clone *
        bundledPathTable A front (period-front) root clone := by
  classical
  let _ : DecidableEq Site := fun a b => Classical.propDecidable (a = b)
  let term (a : Site → X ⊕ Y) :=
    (∏ w, privateField weight w (a w)) *
      ∏ f, kernel (Sum.elim (fun _ => .inl root) a ((rooted positive bound).toLeftRootedGraph.src f))
        (Sum.elim (fun _ => .inl root) a ((rooted positive bound).toLeftRootedGraph.dst f))
  change (∑ a, term a) = _
  rw [show (∑ a, term a) = ∑ c, term ((choiceEquiv (X ⊕ Y)).symm c) from
    ((choiceEquiv (X ⊕ Y)).symm.sum_comp term).symm]
  dsimp only [term]
  simp only [Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fin.prod_univ_two, choiceEquiv_read,
    edgeProduct_eq]
  simp only [Fintype.sum_sum_type, privateField, Sum.elim_inl, Sum.elim_inr, one_mul,
    mul_one, zero_mul, Finset.sum_const_zero, add_zero, read]
  unfold bundledPathTable
  simp only [pow_one, Finset.mul_sum, Finset.sum_mul, mul_assoc, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  apply Finset.sum_congr rfl
  intro clone _
  exact Finset.sum_comm

end Values

end SymPlGH.TwoSorted.ProductPendant
