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
# Braid relations and products of passages with projections beside them absorbed

For two objects `A₁`, `A₂` with idempotents `e₁`, `e₂` (the realized identities of two vacua), passages
`r_b : A_b ⊗ P ⟶ P ⊗ A_b` absorbing `e_b` on both sides and a crossing `k : A₂ ⊗ A₁ ⟶ A₁ ⊗ A₂` absorbing them:

* `braid_of_absorb`: **the braid relation of the passages with `k`** follows from the same relation with the
  projections written beside the passages (the realization of the braid relation of the strands);
* `mulFlip_of_absorb`: **a product followed by the passage is the cable of the passages followed by the product**,
  from the same relation with the projections beside the passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P A₁ A₂ : C}

/-- **The braid relation of two passages through a crossing**, with the projections beside them absorbed. -/
theorem braid_of_absorb {e₁ : A₁ ⟶ A₁} {e₂ : A₂ ⟶ A₂} {r₁ : A₁ ⊗ P ⟶ P ⊗ A₁} {r₂ : A₂ ⊗ P ⟶ P ⊗ A₂}
    {k : A₂ ⊗ A₁ ⟶ A₁ ⊗ A₂} (a₂ : (e₂ ▷ P) ≫ r₂ = r₂)
    (b₂ : r₂ ≫ (P ◁ e₂) = r₂) (ka : (A₂ ◁ e₁) ≫ k = k) (kb : k ≫ (e₁ ▷ A₂) = k)
    (H : (e₂ ⊗ₘ r₁) ≫ (α_ A₂ P A₁).inv ≫ (r₂ ⊗ₘ e₁) ≫ (α_ P A₂ A₁).hom ≫ (P ◁ k) =
      (α_ A₂ A₁ P).inv ≫ (k ▷ P) ≫ (α_ A₁ A₂ P).hom ≫ (e₁ ⊗ₘ r₂) ≫ (α_ A₁ P A₂).inv ≫ (r₁ ⊗ₘ e₂) ≫
        (α_ P A₁ A₂).hom) :
    (A₂ ◁ r₁) ≫ (α_ A₂ P A₁).inv ≫ (r₂ ▷ A₁) ≫ (α_ P A₂ A₁).hom ≫ (P ◁ k) =
      (α_ A₂ A₁ P).inv ≫ (k ▷ P) ≫ (α_ A₁ A₂ P).hom ≫ (A₁ ◁ r₂) ≫ (α_ A₁ P A₂).inv ≫ (r₁ ▷ A₂) ≫
        (α_ P A₁ A₂).hom := by
  have hL : (e₂ ⊗ₘ r₁) ≫ (α_ A₂ P A₁).inv ≫ (r₂ ⊗ₘ e₁) ≫ (α_ P A₂ A₁).hom ≫ (P ◁ k) =
      (A₂ ◁ r₁) ≫ (α_ A₂ P A₁).inv ≫ (r₂ ▷ A₁) ≫ (α_ P A₂ A₁).hom ≫ (P ◁ k) := by
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, a₂, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ka]
  have hR : (α_ A₂ A₁ P).inv ≫ (k ▷ P) ≫ (α_ A₁ A₂ P).hom ≫ (e₁ ⊗ₘ r₂) ≫ (α_ A₁ P A₂).inv ≫ (r₁ ⊗ₘ e₂) ≫
        (α_ P A₁ A₂).hom =
      (α_ A₂ A₁ P).inv ≫ (k ▷ P) ≫ (α_ A₁ A₂ P).hom ≫ (A₁ ◁ r₂) ≫ (α_ A₁ P A₂).inv ≫ (r₁ ▷ A₂) ≫
        (α_ P A₁ A₂).hom := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, kb,
      ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, b₂]
  rw [← hL, H, hR]

/-- **A product followed by the passage is the cable of the passages followed by the product**, with the projections
beside the passages absorbed. -/
theorem mulFlip_of_absorb {A : C} {e : A ⟶ A} {r : A ⊗ P ⟶ P ⊗ A} {M : A ⊗ A ⟶ A} (a : (e ▷ P) ≫ r = r)
    (b : r ≫ (P ◁ e) = r)
    (H : (M ▷ P) ≫ r = (α_ A A P).hom ≫ (e ⊗ₘ r) ≫ (α_ A P A).inv ≫ (r ⊗ₘ e) ≫ (α_ P A A).hom ≫ (P ◁ M)) :
    (M ▷ P) ≫ r = (α_ A A P).hom ≫ (A ◁ r) ≫ (α_ A P A).inv ≫ (r ▷ A) ≫ (α_ P A A).hom ≫ (P ◁ M) := by
  have s1 : (e ▷ (A ⊗ P)) ≫ (A ◁ r) = (A ◁ r) ≫ (e ▷ (P ⊗ A)) := (whisker_exchange e r).symm
  have s2 : (r ▷ A) ≫ ((P ⊗ A) ◁ e) = ((A ⊗ P) ◁ e) ≫ (r ▷ A) := (whisker_exchange r e).symm
  rw [H, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [reassoc_of% s1, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, a, reassoc_of% s2,
    ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, b]

end SymPlGH.Evaluation.Odd.Chains
