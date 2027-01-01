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
# Braid relations and products of returns with projections beside them absorbed

The mirror of `BraidAbsorb` for returns `v_b : P ⊗ A_b ⟶ A_b ⊗ P` (the adjoints of passages), absorbing idempotents
`e_b` on both sides:

* `cableR_of_absorb`: the cable of two returns with the projections of the block words beside them;
* `mulFlipR_of_absorb`: **a product passes back over `P` as the cable of the returns**, from the same relation with the
  projections beside the returns;
* `braidR_of_absorb`: **the braid relation of two returns through a crossing**, likewise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P A₁ A₂ : C}

/-- The cable of two returns with the projections beside them, the projections absorbed. -/
theorem cableR_of_absorb {e₁ : A₁ ⟶ A₁} {e₂ : A₂ ⟶ A₂} {v₁ : P ⊗ A₁ ⟶ A₁ ⊗ P} {v₂ : P ⊗ A₂ ⟶ A₂ ⊗ P}
    (a₂ : (P ◁ e₂) ≫ v₂ = v₂) (b₁ : v₁ ≫ (e₁ ▷ P) = v₁) :
    (v₁ ⊗ₘ e₂) ≫ (α_ A₁ P A₂).hom ≫ (e₁ ⊗ₘ v₂) = (v₁ ▷ A₂) ≫ (α_ A₁ P A₂).hom ≫ (A₁ ◁ v₂) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, a₂,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, b₁]

/-- **A product passes back over `P` as the cable of the returns**, with the projections beside them absorbed. -/
theorem mulFlipR_of_absorb {A : C} {e : A ⟶ A} {v : P ⊗ A ⟶ A ⊗ P} {M : A ⊗ A ⟶ A} (a : (P ◁ e) ≫ v = v)
    (b : v ≫ (e ▷ P) = v)
    (H : (P ◁ M) ≫ v = (α_ P A A).inv ≫ (v ⊗ₘ e) ≫ (α_ A P A).hom ≫ (e ⊗ₘ v) ≫ (α_ A A P).inv ≫ (M ▷ P)) :
    (P ◁ M) ≫ v = (α_ P A A).inv ≫ (v ▷ A) ≫ (α_ A P A).hom ≫ (A ◁ v) ≫ (α_ A A P).inv ≫ (M ▷ P) := by
  rw [H, reassoc_of% (cableR_of_absorb a b)]

/-- **The braid relation of two returns through a crossing**, with the projections beside them absorbed. -/
theorem braidR_of_absorb {e₁ : A₁ ⟶ A₁} {e₂ : A₂ ⟶ A₂} {v₁ : P ⊗ A₁ ⟶ A₁ ⊗ P} {v₂ : P ⊗ A₂ ⟶ A₂ ⊗ P}
    {σ : A₂ ⊗ A₁ ⟶ A₁ ⊗ A₂} (a₁ : (P ◁ e₁) ≫ v₁ = v₁) (b₁ : v₁ ≫ (e₁ ▷ P) = v₁) (a₂ : (P ◁ e₂) ≫ v₂ = v₂)
    (b₂ : v₂ ≫ (e₂ ▷ P) = v₂)
    (H : (P ◁ σ) ≫ (α_ P A₁ A₂).inv ≫ (v₁ ⊗ₘ e₂) ≫ (α_ A₁ P A₂).hom ≫ (e₁ ⊗ₘ v₂) ≫ (α_ A₁ A₂ P).inv =
      (α_ P A₂ A₁).inv ≫ (v₂ ⊗ₘ e₁) ≫ (α_ A₂ P A₁).hom ≫ (e₂ ⊗ₘ v₁) ≫ (α_ A₂ A₁ P).inv ≫ (σ ▷ P)) :
    (P ◁ σ) ≫ (α_ P A₁ A₂).inv ≫ (v₁ ▷ A₂) ≫ (α_ A₁ P A₂).hom ≫ (A₁ ◁ v₂) ≫ (α_ A₁ A₂ P).inv =
      (α_ P A₂ A₁).inv ≫ (v₂ ▷ A₁) ≫ (α_ A₂ P A₁).hom ≫ (A₂ ◁ v₁) ≫ (α_ A₂ A₁ P).inv ≫ (σ ▷ P) := by
  rw [← reassoc_of% (cableR_of_absorb a₂ b₁), H, reassoc_of% (cableR_of_absorb a₁ b₂)]

end SymPlGH.Evaluation.Odd.Chains
