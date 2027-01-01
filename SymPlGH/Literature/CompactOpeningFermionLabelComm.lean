module

public import SymPlGH.Literature.CompactOpeningStructuralLabelsComm

/-!
# A label of order two passes every label to its inverse

See Lemma 17.16. In a braided monoidal category an invertible label whose square is the
unit is its own inverse, and the labels commute, so every label times it is its inverse times that label
(`InvertibleLabel.mul_eq_inv_mul_of_sq`); in particular for a neutral fermion label (`square`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **An invertible label of order two is its own inverse.** -/
theorem InvertibleLabel.inv_eq_of_sq {a : InvertibleLabel C} (h : a ^ 2 = 1) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h)

/-- **Every label times a label of order two is its inverse times that label.** -/
theorem InvertibleLabel.mul_eq_inv_mul_of_sq {a : InvertibleLabel C} (h : a ^ 2 = 1) (b : InvertibleLabel C) :
    b * a = a⁻¹ * b := by
  rw [InvertibleLabel.inv_eq_of_sq h, InvertibleLabel.mul_comm]

end SymPlGH.CompactOpening
