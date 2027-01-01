module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# The laws of a self-passage on the range of a projection, cut by the projection (Lemmas 15.16 and 15.17)

Lemmas 15.17 and 15.16.

For a projection `e` of an object `H` and a self-passage `X` of `H` supported on `e ⊗ e`, the laws of a vacuum
passage written on `H` with whiskers by the identity (natural for a product and a unit supported on `e`, braided) are
the same laws with the whiskers replaced by tensor products with `e`, the associators followed by the projections:
`CrossCut.whiskerRight_comp`, `CrossCut.mul_rhs`, `CrossCut.unit_rhs`, `CrossCut.braid_lhs`, `CrossCut.braid_rhs`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CrossCut

variable {H : C} {e : H ⟶ H} {X : H ⊗ H ⟶ H ⊗ H} (he : e ≫ e = e)
  (hX : (e ⊗ₘ e) ≫ X ≫ (e ⊗ₘ e) = X)

include he hX

/-- The cut self-passage absorbs the projections on its source. -/
theorem tensor_comp : (e ⊗ₘ e) ≫ X = X := by
  rw [← hX, ← Category.assoc, tensorHom_comp_tensorHom, he]

/-- The cut self-passage lands in the tensor of ranges. -/
theorem comp_tensor : X ≫ (e ⊗ₘ e) = X := by
  rw [← hX, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, he]

/-- The passage `X` absorbs the projection `e` on its second input. -/
theorem whiskerLeft_e_comp : (H ◁ e) ≫ X = X := by
  rw [← tensor_comp he hX, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, he]

/-- The passage `X` absorbs the projection `e` on its first input. -/
theorem whiskerRight_e_comp : (e ▷ H) ≫ X = X := by
  rw [← tensor_comp he hX, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, he]

/-- The passage `X` is fixed by the projection `e` on its second output. -/
theorem comp_whiskerLeft_e : X ≫ (H ◁ e) = X := by
  rw [← comp_tensor he hX, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, he]

/-- The passage `X` is fixed by the projection `e` on its first output. -/
theorem comp_whiskerRight_e : X ≫ (e ▷ H) = X := by
  rw [← comp_tensor he hX, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, he]

/-- A map whiskered on the right before the self-passage is the map tensored with `e`. -/
theorem whiskerRight_comp {Z : C} (f : Z ⟶ H) : (f ▷ H) ≫ X = (f ⊗ₘ e) ≫ X := by
  rw [tensorHom_def, Category.assoc, whiskerLeft_e_comp he hX]

/-- `(e ⊗ X) α⁻¹ (X ⊗ e) = (1 ⊗ X) α⁻¹ (X ⊗ e)`. -/
@[reassoc]
theorem tensor_X_assoc_inv_X :
    (e ⊗ₘ X) ≫ (α_ H H H).inv ≫ (X ⊗ₘ e) = (H ◁ X) ≫ (α_ H H H).inv ≫ (X ⊗ₘ e) := by
  rw [tensorHom_def' e X, Category.assoc, associator_inv_naturality_left_assoc, tensorHom_def X e,
    ← comp_whiskerRight_assoc, whiskerRight_e_comp he hX]

/-- `(1 ⊗ X) α⁻¹ (X ⊗ e) = (1 ⊗ X) α⁻¹ (X ⊗ 1)`. -/
@[reassoc]
theorem whiskerLeft_X_assoc_inv_X :
    (H ◁ X) ≫ (α_ H H H).inv ≫ (X ⊗ₘ e) = (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) := by
  rw [tensorHom_def' X e, ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    comp_whiskerLeft_e he hX]

/-- `(X ⊗ e) α (e ⊗ X) = (X ⊗ 1) α (1 ⊗ X)`. -/
@[reassoc]
theorem X_tensor_assoc_X :
    (X ⊗ₘ e) ≫ (α_ H H H).hom ≫ (e ⊗ₘ X) = (X ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ X) := by
  rw [tensorHom_def X e, Category.assoc, associator_naturality_right_assoc, tensorHom_def e X,
    whisker_exchange_assoc, ← whiskerLeft_comp, whiskerLeft_e_comp he hX, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, comp_whiskerRight_e he hX]

/-- `(X ⊗ e) α (e ⊗ e ⊗ e) = (X ⊗ e) α`. -/
@[reassoc]
theorem X_tensor_assoc_proj :
    (X ⊗ₘ e) ≫ (α_ H H H).hom ≫ (e ⊗ₘ (e ⊗ₘ e)) = (X ⊗ₘ e) ≫ (α_ H H H).hom := by
  rw [← associator_naturality, tensorHom_comp_tensorHom_assoc, comp_tensor he hX, he]

/-- `(X ⊗ e) α (e ⊗ m) = (X ⊗ 1) α (1 ⊗ m)` for `m` supported on `e ⊗ e`. -/
theorem X_tensor_assoc_m {Z : C} {m : H ⊗ H ⟶ Z} (hm : (e ⊗ₘ e) ≫ m = m) :
    (X ⊗ₘ e) ≫ (α_ H H H).hom ≫ (e ⊗ₘ m) = (X ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ m) := by
  have hm' : (H ◁ e) ≫ m = m := by
    rw [← hm, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, he]
  rw [tensorHom_def X e, Category.assoc, associator_naturality_right_assoc, tensorHom_def' e m,
    ← whiskerLeft_comp_assoc, hm', whisker_exchange, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, comp_whiskerRight_e he hX]

/-- **The naturality for a product, cut by the projection**: the right side. -/
theorem mul_rhs {m : H ⊗ H ⟶ H} (hm : (e ⊗ₘ e) ≫ m = m) :
    (α_ H H H).hom ≫ (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ m) =
      ((α_ H H H).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ X) ≫ ((α_ H H H).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (X ⊗ₘ e) ≫
        ((α_ H H H).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ m) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, he,
    tensor_comp he hX, hm]
  rw [tensor_X_assoc_inv_X_assoc he hX, X_tensor_assoc_m he hX hm]

omit hX in
/-- **The naturality for a unit, cut by the projection**: the right side. -/
theorem unit_rhs {u : 𝟙_ C ⟶ H} : e ≫ (ρ_ H).inv ≫ (H ◁ u) = e ≫ (ρ_ H).inv ≫ (e ⊗ₘ u) := by
  conv_rhs => rw [tensorHom_def, ← rightUnitor_inv_naturality_assoc, ← Category.assoc e e, he]

/-- **The braid relation, cut by the projection**: the left side. -/
theorem braid_lhs :
    (X ▷ H) ≫ ((α_ H H H).hom ≫ (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) ≫ (α_ H H H).hom) =
      (X ⊗ₘ e) ≫ (((α_ H H H).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ X) ≫ ((α_ H H H).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫
        (X ⊗ₘ e) ≫ ((α_ H H H).hom ≫ (e ⊗ₘ (e ⊗ₘ e)))) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, he, tensor_comp he hX]
  rw [X_tensor_assoc_proj he hX, X_tensor_assoc_X_assoc he hX, whiskerLeft_X_assoc_inv_X_assoc he hX]

/-- **The braid relation, cut by the projection**: the right side. -/
theorem braid_rhs :
    ((α_ H H H).hom ≫ (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) ≫ (α_ H H H).hom) ≫ (H ◁ X) =
      (((α_ H H H).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ X) ≫ ((α_ H H H).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫
        (X ⊗ₘ e) ≫ ((α_ H H H).hom ≫ (e ⊗ₘ (e ⊗ₘ e)))) ≫ (e ⊗ₘ X) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, he, tensor_comp he hX]
  rw [tensor_X_assoc_inv_X_assoc he hX, X_tensor_assoc_X he hX]

end CrossCut

end SymPlGH.Evaluation.Odd.Structure
