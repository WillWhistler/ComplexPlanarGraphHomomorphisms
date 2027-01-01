module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The action in the middle of legs precomposed with maps of the acting objects (Lemma 15.17)

Lemma 15.17 (the two legs of `J` act on the pair in the middle).

For legs `r : M ⊗ X₁ → M`, `l : X₂ ⊗ N → N` and maps `f : X₁' → X₁`, `g : X₂' → X₂`, the action in the middle of the
legs `(M ◁ f) ≫ r` and `(g ▷ N) ≫ l` is the action in the middle of `r`, `l` after `f ⊗ g` in the middle
(`midTensor_whisker_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The action in the middle of legs precomposed with maps** is the action in the middle after the tensor of the
maps in the middle. -/
theorem midTensor_whisker_legs {M N X₁ X₂ X₁' X₂' : C} (r : M ⊗ X₁ ⟶ M) (l : X₂ ⊗ N ⟶ N) (f : X₁' ⟶ X₁)
    (g : X₂' ⟶ X₂) :
    midTensor ((M ◁ f) ≫ r) ((g ▷ N) ≫ l) = ((M ◁ (f ⊗ₘ g)) ▷ N) ≫ midTensor r l := by
  unfold midTensor
  have e : (((M ◁ f) ≫ r) ▷ X₂') ▷ N ≫ (α_ M X₂' N).hom ≫ (M ◁ ((g ▷ N) ≫ l)) =
      (((M ◁ f) ▷ X₂') ▷ N) ≫ ((M ⊗ X₁) ◁ g) ▷ N ≫ ((r ▷ X₂) ▷ N) ≫ (α_ M X₂ N).hom ≫ (M ◁ l) := by
    have x := whisker_exchange r g
    calc _ = (((M ◁ f) ▷ X₂') ▷ N) ≫ ((r ▷ X₂') ≫ (M ◁ g)) ▷ N ≫ (α_ M X₂ N).hom ≫ (M ◁ l) := by
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
      _ = _ := by
          rw [← x]
          simp only [comp_whiskerRight, Category.assoc]
  rw [e, tensorHom_def]
  monoidal

end SymPlGH.Evaluation.Odd.Chains
