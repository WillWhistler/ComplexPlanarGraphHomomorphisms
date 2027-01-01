module

public import SymPlGH.Literature.RightTensorCurl
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The curl of the unit

See Theorem 13.32. In a braided category the right curl of the unit with a cup `c` and
a cap `k` is the closed loop `c ≫ k` (`rightTensorCurl_unit`), since the self-crossing of the unit
is trivial.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The curl of the unit is the closed loop.** -/
theorem rightTensorCurl_unit {D : C} (c : 𝟙_ C ⟶ 𝟙_ C ⊗ D) (k : 𝟙_ C ⊗ D ⟶ 𝟙_ C) :
    rightTensorCurl c k (β_ (𝟙_ C) (𝟙_ C)).hom = c ≫ k := by
  rw [rightTensorCurl, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← unitors_equal,
    ← unitors_inv_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]

end SymPlGH.Tensor.Symmetry
