module

public import SymPlGH.Hardness.Ordinary.CompilerExpand

/-!
# Splitting a labelled product into its four coordinates

See Lemma 38.3.

For a finite set `W` of vertices labelled in a product `A × B × D × F`, a sum
over labellings of a product that factors into a part depending on the
first and second coordinates, one on the first and third, and one on the
first and fourth, is the sum over the first coordinate of the product of
the three partial sums (`sum_split4`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators Classical

variable {W A B D F : Type} [Fintype W] [DecidableEq W] [Fintype A] [Fintype B] [Fintype D] [Fintype F]

/-- **The coordinate split** of a sum over labellings. -/
theorem sum_split4 (r : (W → A) → (W → B) → ℂ) (s : (W → A) → (W → D) → ℂ)
    (t : (W → A) → (W → F) → ℂ) :
    ∑ Λ : W → A × B × D × F, r (fun w => (Λ w).1) (fun w => (Λ w).2.1) *
        s (fun w => (Λ w).1) (fun w => (Λ w).2.2.1) * t (fun w => (Λ w).1) (fun w => (Λ w).2.2.2) =
      ∑ ω : W → A, (∑ p : W → B, r ω p) * (∑ x : W → D, s ω x) * ∑ a : W → F, t ω a := by
  let e1 : (W → A × B × D × F) ≃ (W → A) × (W → B × D × F) := Equiv.arrowProdEquivProdArrow _ _ _
  let e2 : (W → B × D × F) ≃ (W → B) × (W → D × F) := Equiv.arrowProdEquivProdArrow _ _ _
  let e3 : (W → D × F) ≃ (W → D) × (W → F) := Equiv.arrowProdEquivProdArrow _ _ _
  rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← e2.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e3.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  rfl

end SymPlGH.Hardness.Ordinary
