module

public import SymPlGH.Evaluation.Parity.SortedIncidence
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# The sorted incidence sum at class level

Lemma 6.1 (at distinct terminal vertices the physical tensor is the class tensor pulled back
along the class map times `∏ β_{x_j}^{d_j}`), in sorted mode: for the physical edge
`φ_x Λ(i(x), α)` the incidence sum with the two marks pinned at `x` is
`∏_j φ_{x_j}^{d_j}` times the class-level incidence value with the
moment `W(d)` at every private left vertex of degree `d`
(`incidenceSum_eq_classes`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {W R E : Type} [Fintype W] [Fintype R] [Fintype E]

/-- The degree of a left vertex of an incidence. -/
def leftDegree (I : Incidence (Fin 2 ⊕ W) R E) (l : Fin 2 ⊕ W) : ℕ :=
  (Finset.univ.filter (fun e => I.left e = l)).card

/-- The class-level row fields: one at the marks, the moment of the
degree at a private left vertex. -/
def classField {K : Type} [CommSemiring K] {q n : ℕ} (cls : Fin q → Fin n) (φ : Fin q → K)
    (I : Incidence (Fin 2 ⊕ W) R E) : Fin 2 ⊕ W → Fin n → K
  | .inl _ => fun _ => 1
  | .inr w => fun c => classMoment cls φ c (leftDegree I (.inr w))

/-- A pinned sum over the left colourings is a sum over the private ones. -/
theorem pinnedSum_eq {K : Type} [AddCommMonoid K] {n : ℕ} (pin : Fin 2 → Fin n)
    (p : (Fin 2 ⊕ W → Fin n) → Prop) [DecidablePred p] (hp : ∀ X, p X ↔ ∀ i, X (.inl i) = pin i)
    (F : (Fin 2 ⊕ W → Fin n) → K) :
    (∑ X ∈ Finset.univ.filter p, F X) = ∑ c : W → Fin n, F (Sum.elim pin c) := by
  rw [Finset.sum_filter]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) W (Fin n)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single pin]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [ite_eq_left]
    · rfl
    · exact (hp _).mpr fun i => rfl
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right]
    intro h
    exact hp' (funext fun i => (hp _).mp h i)
  · simp

/-- The pinned value sums over the colourings of the private left vertices. -/
theorem rowBoundaryBlockValue_eq {K : Type} [Field K] {n : ℕ} (I : Incidence (Fin 2 ⊕ W) R E)
    (F : Matrix (Fin n) (Fin n) K) (field : Fin 2 ⊕ W → Fin n → K) (pin : Fin 2 → Fin n) :
    I.rowBoundaryBlockValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ W)) F field pin =
      ∑ c : W → Fin n, (∏ l, field l (Sum.elim pin c l)) *
        ∑ b : R → Fin n, ∏ e, F (Sum.elim pin c (I.left e)) (b (I.right e)) := by
  unfold Incidence.rowBoundaryBlockValue
  convert pinnedSum_eq pin _ (fun X => Iff.rfl) (fun X => (∏ l, field l (X l)) *
    ∑ b : R → Fin n, ∏ e, F (X (I.left e)) (b (I.right e))) using 3
  ext X
  simp

/-- **Physical colours contract to classes in a sorted incidence.** -/
theorem incidenceSum_eq_classes {K : Type} [Field K] {q n : ℕ} (cls : Fin q → Fin n) (φ : Fin q → K)
    (Λ : Matrix (Fin n) (Fin n) K) (I : Incidence (Fin 2 ⊕ W) R E) (x : Fin 2 → Fin q) :
    (∑ a : W → Fin q, ∑ b : R → Fin n, ∏ e,
        φ (Sum.elim x a (I.left e)) * Λ (cls (Sum.elim x a (I.left e))) (b (I.right e))) =
      (∏ i, φ (x i) ^ leftDegree I (.inl i)) *
        I.rowBoundaryBlockValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ W)) Λ (classField cls φ I)
          (fun i => cls (x i)) := by
  rw [rowBoundaryBlockValue_eq]
  have phase (a : W → Fin q) :
      (∏ e, φ (Sum.elim x a (I.left e))) =
        (∏ i, φ (x i) ^ leftDegree I (.inl i)) * ∏ w, φ (a w) ^ leftDegree I (.inr w) := by
    rw [← SymPlGH.TwoSorted.prod_weight_pow_fibreCount I.left (fun l => φ (Sum.elim x a l)),
      Fintype.prod_sum_type]
    unfold leftDegree
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;> congr 1 <;> congr 1 <;> ext e <;> simp
  calc (∑ a : W → Fin q, ∑ b : R → Fin n, ∏ e,
        φ (Sum.elim x a (I.left e)) * Λ (cls (Sum.elim x a (I.left e))) (b (I.right e)))
      = (∏ i, φ (x i) ^ leftDegree I (.inl i)) * ∑ a : W → Fin q,
          (∑ b : R → Fin n, ∏ e, Λ (Sum.elim (fun i => cls (x i)) (fun w => cls (a w)) (I.left e))
            (b (I.right e))) * ∏ w, φ (a w) ^ leftDegree I (.inr w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.prod_mul_distrib, phase]
        have hcls : ∀ e, cls (Sum.elim x a (I.left e)) =
            Sum.elim (fun i => cls (x i)) (fun w => cls (a w)) (I.left e) := by
          intro e; rcases I.left e <;> rfl
        simp only [hcls]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = (∏ i, φ (x i) ^ leftDegree I (.inl i)) * ∑ c : W → Fin n,
          (∑ b : R → Fin n, ∏ e, Λ (Sum.elim (fun i => cls (x i)) c (I.left e)) (b (I.right e))) *
            ∏ w, ∑ colour : Fin q, if cls colour = c w then φ colour ^ leftDegree I (.inr w) else 0 := by
        congr 1
        exact sum_class_fibres cls (fun w α => φ α ^ leftDegree I (.inr w))
          (fun c => ∑ b : R → Fin n, ∏ e, Λ (Sum.elim (fun i => cls (x i)) c (I.left e)) (b (I.right e)))
    _ = _ := by
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.prod_sum_type, mul_comm]
        simp only [classField, Sum.elim_inr, Finset.prod_const_one, one_mul, classMoment]
        congr

end SymPlGH.Evaluation.Parity
