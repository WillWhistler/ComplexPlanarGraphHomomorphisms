module

public import SymPlGH.Evaluation.Odd.Chains.ChartLeftActState
public import SymPlGH.Evaluation.Odd.Chains.BlockActRightLeg

/-!
# States beside units and the cut coevaluation contracted by the right action (Lemma 15.16 and Section 15)

Lemma 15.16 and Section 15.

* `Chains.state_whiskerRight_tensor`, `Chains.state_whiskerLeft_tensor`: a state beside the unit of another letter,
  followed by two maps, is the tensor product of the two images;
* `Chains.state_capAct_cut`: **a state of `Wᵛ` beside the coevaluation cut by an idempotent `e` on both sides, followed
  by the right action through the evaluation, is `e` times the state**, by the snake identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A state beside the unit of another letter (on its left), followed by two maps, is the tensor product of the
images. -/
theorem state_whiskerRight_tensor {A A' B B' : C} (u : 𝟙_ C ⟶ A) (s : 𝟙_ C ⟶ B) (f : A ⟶ A') (g : B ⟶ B') :
    s ≫ (λ_ B).inv ≫ (u ▷ B) ≫ (f ⊗ₘ g) = (λ_ (𝟙_ C)).inv ≫ ((u ≫ f) ⊗ₘ (s ≫ g)) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom]

/-- A state beside the unit of another letter (on its right), followed by two maps, is the tensor product of the
images. -/
theorem state_whiskerLeft_tensor {A A' B B' : C} (s : 𝟙_ C ⟶ A) (u : 𝟙_ C ⟶ B) (f : A ⟶ A') (g : B ⟶ B') :
    s ≫ (ρ_ A).inv ≫ (A ◁ u) ≫ (f ⊗ₘ g) = (λ_ (𝟙_ C)).inv ≫ ((s ≫ f) ⊗ₘ (u ≫ g)) := by
  rw [rightUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, unitors_inv_equal]

end Generic

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A state of `Wᵛ` beside the coevaluation cut by `e` on both sides, followed by the right action through the
evaluation, is `e` times the state** (the snake identity of the wire), read on `Wᵛ ⊗ 1` and `(W ⊗ 1) ⊗ (Wᵛ ⊗ 1)`
through a map `R` reading as the right action between the unitors. -/
theorem state_capAct_cut {W Wd : C} (capd : 𝟙_ C ⟶ W ⊗ Wd) (ev : Wd ⊗ W ⟶ 𝟙_ C)
    (hsn : (ρ_ Wd).inv ≫ (Wd ◁ capd) ≫ (α_ Wd W Wd).inv ≫ (ev ▷ Wd) ≫ (λ_ Wd).hom = 𝟙 Wd)
    (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e)
    (R : (Wd ⊗ 𝟙_ C) ⊗ ((W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C)) ⟶ Wd ⊗ 𝟙_ C)
    (hR : ((Wd ⊗ 𝟙_ C) ◁ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ≫ R =
      ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫ dualRightAct ev ≫ (ρ_ Wd).inv) (t : 𝟙_ C ⟶ Wd ⊗ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ ((capd ≫ lact e (W ⊗ Wd) ≫ ract e (W ⊗ Wd)) ≫ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv))) ≫ R =
      e ≫ t := by
  have h1 := state_lact_ract capd e he
  have h2 : t ⊗ₘ ((capd ≫ lact e (W ⊗ Wd) ≫ ract e (W ⊗ Wd)) ≫ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) =
      (t ▷ 𝟙_ C) ≫ ((Wd ⊗ 𝟙_ C) ◁ e) ≫ ((Wd ⊗ 𝟙_ C) ◁ capd) ≫
        ((Wd ⊗ 𝟙_ C) ◁ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) := by
    rw [h1, MonoidalCategory.tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hsn' : (ρ_ (Wd ⊗ 𝟙_ C)).inv ≫ ((Wd ⊗ 𝟙_ C) ◁ capd) ≫ ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫ dualRightAct ev ≫
      (ρ_ Wd).inv = 𝟙 _ := by
    have k := coev_rightAct_unitor capd ev hsn 1
    simp only [one_smul] at k
    unfold dualRightAct
    simpa only [Category.assoc] using k
  calc (λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ ((capd ≫ lact e (W ⊗ Wd) ≫ ract e (W ⊗ Wd)) ≫
          ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv))) ≫ R
      = ((λ_ (𝟙_ C)).inv ≫ (t ▷ 𝟙_ C) ≫ ((Wd ⊗ 𝟙_ C) ◁ e)) ≫ ((Wd ⊗ 𝟙_ C) ◁ capd) ≫
          (((Wd ⊗ 𝟙_ C) ◁ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ≫ R) := by
        rw [h2]
        simp only [Category.assoc]
    _ = e ≫ t ≫ ((ρ_ (Wd ⊗ 𝟙_ C)).inv ≫ ((Wd ⊗ 𝟙_ C) ◁ capd) ≫ ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫
          dualRightAct ev ≫ (ρ_ Wd).inv) := by
        rw [hR, scalar_state_rightUnitor]
        simp only [Category.assoc]
    _ = e ≫ t := by rw [hsn', Category.comp_id]

end Linear

end SymPlGH.Evaluation.Odd.Chains
