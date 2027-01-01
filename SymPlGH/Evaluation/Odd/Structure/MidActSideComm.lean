module

public import SymPlGH.Evaluation.Odd.Structure.BalancedProjection

/-!
# A left action on the first letter of a pair commutes with a middle action (Lemma 15.17)

Lemma 15.17 (the legs of `J` act in the middle of a pair), Lemma 15.17 (the host acts on one
letter by its turned action).

If a left action `A : H ⊗ Md ⟶ Md` commutes with the right action `f : Md ⊗ X ⟶ Md`,
`α⁻¹ (A ▷ X) f = (H ◁ f) A`, then `A` acting on the first letter of the pair `Md ⊗ M` commutes with the middle action
`midAct s f g` of every element `s : 𝟙 ⟶ X ⊗ Y` (`midAct_leftFirst_comm`). Likewise a right action on the second
letter commuting with the left action `g` commutes with `midAct s f g` (`midAct_rightSecond_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The insertion beside a left factor `H`, through the associators. -/
theorem midIns_assoc_left {H Md M X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) :
    (α_ H Md M).inv ≫ midIns (Md := H ⊗ Md) (M := M) s =
      (H ◁ midIns (Md := Md) (M := M) s) ≫ (α_ H (Md ⊗ X) (Y ⊗ M)).inv ≫ ((α_ H Md X).inv ▷ (Y ⊗ M)) := by
  unfold midIns
  monoidal

/-- **A left action on the first letter commutes with a middle action** (Lemma 15.17). -/
theorem midAct_leftFirst_comm {H Md M X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (f : Md ⊗ X ⟶ Md) (g : Y ⊗ M ⟶ M)
    (A : H ⊗ Md ⟶ Md) (hA : (α_ H Md X).inv ≫ (A ▷ X) ≫ f = (H ◁ f) ≫ A) :
    (H ◁ midAct s f g) ≫ (α_ H Md M).inv ≫ (A ▷ M) = ((α_ H Md M).inv ≫ (A ▷ M)) ≫ midAct s f g := by
  have e1 : (A ▷ M) ≫ midIns (Md := Md) (M := M) s = midIns (Md := H ⊗ Md) (M := M) s ≫ ((A ▷ X) ▷ (Y ⊗ M)) := by
    unfold midIns
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
    simp only [Category.assoc]
  rw [midAct_eq, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← Category.assoc (α_ H Md M).inv, midIns_assoc_left]
  simp only [Category.assoc]
  congr 1
  rw [← id_tensorHom, associator_inv_naturality_assoc, ← tensorHom_id A, tensorHom_comp_tensorHom,
    ← tensorHom_id (α_ H Md X).inv, ← tensorHom_id (A ▷ X), tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
  congr 2
  · rw [id_tensorHom, ← hA, Category.assoc]
  · simp only [Category.id_comp, Category.comp_id]

/-- The insertion beside a right factor `H`, through the associators. -/
theorem midIns_assoc_right {H Md M X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) :
    (α_ Md M H).hom ≫ midIns (Md := Md) (M := M ⊗ H) s =
      (midIns (Md := Md) (M := M) s ▷ H) ≫ (α_ (Md ⊗ X) (Y ⊗ M) H).hom ≫ ((Md ⊗ X) ◁ (α_ Y M H).hom) := by
  unfold midIns
  monoidal

/-- **A right action on the second letter commutes with a middle action** (Lemma 15.17): if a right
action `A : M ⊗ H ⟶ M` commutes with the left action `g : Y ⊗ M ⟶ M`, `α (Y ◁ A) g = (g ▷ H) A`, then `A` acting on
the second letter of `Md ⊗ M` commutes with `midAct s f g`. -/
theorem midAct_rightSecond_comm {H Md M X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (f : Md ⊗ X ⟶ Md) (g : Y ⊗ M ⟶ M)
    (A : M ⊗ H ⟶ M) (hA : (α_ Y M H).hom ≫ (Y ◁ A) ≫ g = (g ▷ H) ≫ A) :
    (midAct s f g ▷ H) ≫ (α_ Md M H).hom ≫ (Md ◁ A) = ((α_ Md M H).hom ≫ (Md ◁ A)) ≫ midAct s f g := by
  have e1 : (Md ◁ A) ≫ midIns (Md := Md) (M := M) s =
      midIns (Md := Md) (M := M ⊗ H) s ≫ ((Md ⊗ X) ◁ (Y ◁ A)) := by
    unfold midIns
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, leftUnitor_inv_naturality, MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc (f := 𝟙_ C ◁ A), whisker_exchange,
      MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc (f := (X ⊗ Y) ◁ A),
      associator_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]
    simp only [Category.assoc]
  rw [midAct_eq, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← Category.assoc (α_ Md M H).hom, midIns_assoc_right]
  simp only [Category.assoc]
  congr 1
  rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom Md A, tensorHom_comp_tensorHom,
    ← id_tensorHom (Md ⊗ X) (α_ Y M H).hom, ← id_tensorHom (Md ⊗ X) (Y ◁ A), tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom]
  congr 2
  · simp only [Category.id_comp, Category.comp_id]
  · rw [tensorHom_id, ← hA, Category.assoc]

end SymPlGH.Evaluation.Odd.Structure
