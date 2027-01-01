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
# The product of the middle pair through the unitors of its letters (Lemma 15.17)

See Lemma 15.17 (the product of the middle pair `W Wᵛ` is the cap of the two middle letters).

* `pairMid_pad`: let `u : W ⟶ A`, `v : V ⟶ B` (with `v ≫ v' = 1`) move the letters of the middle pair to other
  spellings, and let a right action `ra : B ⊗ (A ⊗ B) ⟶ B` satisfy `(B ◁ (u ⊗ v)) ≫ ra = (v' ▷ (W ⊗ V)) ≫ rc ≫ v`
  for the action `rc : V ⊗ (W ⊗ V) ⟶ V` through the cap. **Then the product `α ≫ (A ◁ ra)` of the moved pair
  restricts to the product `α ≫ (W ◁ rc)` of the pair**: `((u ⊗ v) ⊗ (u ⊗ v)) ≫ α ≫ (A ◁ ra) =
  (α ≫ (W ◁ rc)) ≫ (u ⊗ v)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe w x

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

/-- **The product of the middle pair through the unitors of its letters.** -/
theorem pairMid_pad {W V A B : C} (u : W ⟶ A) (v : V ⟶ B) (v' : B ⟶ V) (hv : v ≫ v' = 𝟙 V)
    (ra : B ⊗ (A ⊗ B) ⟶ B) (rc : V ⊗ (W ⊗ V) ⟶ V)
    (hpad : (B ◁ (u ⊗ₘ v)) ≫ ra = (v' ▷ (W ⊗ V)) ≫ rc ≫ v) :
    ((u ⊗ₘ v) ⊗ₘ (u ⊗ₘ v)) ≫ (α_ A B (A ⊗ B)).hom ≫ (A ◁ ra) =
      ((α_ W V (W ⊗ V)).hom ≫ (W ◁ rc)) ≫ (u ⊗ₘ v) := by
  have h1 : (v ⊗ₘ (u ⊗ₘ v)) ≫ ra = rc ≫ v := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hpad, ← Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, hv, MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [← Category.assoc, MonoidalCategory.associator_naturality, Category.assoc,
    ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, h1,
    Category.assoc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

end SymPlGH.Evaluation.Odd.Chains
