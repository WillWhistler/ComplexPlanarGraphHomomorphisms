module

public import SymPlGH.Evaluation.Odd.Detectors.PassNatural

/-!
# Maps of carriers natural for the passages of a tensor product (Section 15)

Lemma 15.17 (the passage of the vacuum through the host, the cable of the passages of the two
vacuum lifts), Lemma 15.16.

* `PassNatural.tensorLeft`: **a map of carriers natural for the passages of `A` and of `B` is natural for the passage of
  `A ⊗ B`**;
* `PassNatural.congr`: naturality depends on the maps of the passages only;
* `unit_tensor_unit_mul`: a left unit `η` of a product `m` satisfies `m (η ⊗ η) = η` on the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PassNatural

/-- **Naturality depends only on the maps of the passages.** -/
theorem congr {X Z Z' : C} {p p' : Passage d X Z} {q q' : Passage d X Z'} {g : Z ⟶ Z'}
    (hp : p.map = p'.map) (hq : q.map = q'.map) (h : PassNatural p q g) : PassNatural p' q' g := by
  unfold PassNatural at *
  rw [← hp, ← hq]
  exact h

/-- **A map of carriers natural for the passages of `A` and of `B` is natural for the passage of `A ⊗ B`.** -/
theorem tensorLeft {A B Z Z' : C} {p : Passage d A Z} {q : Passage d A Z'} {p' : Passage d B Z}
    {q' : Passage d B Z'} {g : Z ⟶ Z'} (h : PassNatural p q g) (h' : PassNatural p' q' g) :
    PassNatural (p.tensorLeft p') (q.tensorLeft q') g := by
  unfold PassNatural at *
  simp only [Passage.tensorLeft]
  calc ((A ⊗ B) ◁ g) ≫ (α_ A B Z').hom ≫ (A ◁ q'.map) ≫ (α_ A Z' B).inv ≫ (q.map ▷ B) ≫ (α_ Z' A B).hom
      = 𝟙 _ ⊗≫ (A ◁ ((B ◁ g) ≫ q'.map)) ⊗≫ (q.map ▷ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ (p'.map ≫ (g ▷ B))) ⊗≫ (q.map ▷ B) ⊗≫ 𝟙 _ := by rw [h']
    _ = 𝟙 _ ⊗≫ (A ◁ p'.map) ⊗≫ (((A ◁ g) ≫ q.map) ▷ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ p'.map) ⊗≫ ((p.map ≫ (g ▷ A)) ▷ B) ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by monoidal

end PassNatural

/-- **A left unit on the unit**: if `λ⁻¹ (η ⊗ 1) m = 1`, then `m (η ⊗ η) = η` on the unit. -/
theorem unit_tensor_unit_mul {X : C} (η : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X) (h : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) :
    ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) ≫ m = η := by
  calc ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) ≫ m = η ≫ ((λ_ X).inv ≫ (η ▷ X) ≫ m) := by
        rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, ← Category.assoc (λ_ (𝟙_ C)).inv,
          ← MonoidalCategory.leftUnitor_inv_naturality]
        simp only [Category.assoc]
    _ = η := by rw [h, Category.comp_id]

end SymPlGH.Evaluation.Odd.Detectors
