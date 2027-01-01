module

public import SymPlGH.Literature.CompactOpeningStructuralLabels
public import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The labels of a braided category commute

See Lemma 17.16. In a braided monoidal
category the isomorphism classes of objects form a commutative monoid, the braiding identifying `a ⊗ b` with `b ⊗ a`,
so the invertible labels commute (`InvertibleLabel.mul_comm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The invertible labels of a braided category commute.** -/
theorem InvertibleLabel.mul_comm (a b : InvertibleLabel C) : a * b = b * a :=
  Units.ext (_root_.mul_comm (a : Skeleton C) b)

end SymPlGH.CompactOpening
