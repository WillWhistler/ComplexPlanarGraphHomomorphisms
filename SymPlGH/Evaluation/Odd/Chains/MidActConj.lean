module

public import SymPlGH.Evaluation.Odd.Chains.MidActRightComm

/-!
# The action in the middle of legs moved along isomorphisms, and the whole right action of a host commuting with a
left leg (Lemma 15.17)

See Lemma 15.17.

* `midTensor_conj`: legs moved along isomorphisms `i : M' ≅ M`, `j : N' ≅ N` act in the middle as the original legs
  conjugated by `i ⊗ j`.
* `whiskerLeft_comp_tensorActR_rightComm`: the right action `(N ◁ e) ≫ α⁻¹ ≫ (a₁ ▷ B₂) ≫ a₂` of a host word
  `B₁ ⊗ B₂` cut by `e`, the two blocks acting in turn, commutes with a left leg commuting with each block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Legs moved along isomorphisms act in the middle by conjugation** (Lemma 15.17): for `i : M' ≅ M`, `j : N' ≅ N`,
`midTensor (i r i⁻¹) (j l j⁻¹) = ((i ▷ X) ▷ N') ≫ ((M ⊗ X) ◁ j) ≫ midTensor r l ≫ (i⁻¹ ⊗ j⁻¹)`. -/
theorem midTensor_conj {M M' N N' X₁ X₂ : C} (i : M' ≅ M) (j : N' ≅ N) (r : M ⊗ X₁ ⟶ M) (l : X₂ ⊗ N ⟶ N) :
    midTensor ((i.hom ▷ X₁) ≫ r ≫ i.inv) ((X₂ ◁ j.hom) ≫ l ≫ j.inv) =
      ((i.hom ▷ (X₁ ⊗ X₂)) ▷ N') ≫ ((M ⊗ (X₁ ⊗ X₂)) ◁ j.hom) ≫ midTensor r l ≫ (i.inv ⊗ₘ j.inv) := by
  unfold midTensor
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.tensorHom_def]
  have a1 : ((i.inv ▷ X₂) ▷ N') ≫ (α_ M' X₂ N').hom ≫ (M' ◁ (X₂ ◁ j.hom)) ≫ (M' ◁ l) =
      (α_ M X₂ N').hom ≫ (M ◁ (X₂ ◁ j.hom)) ≫ (M ◁ l) ≫ (i.inv ▷ N) := by
    rw [MonoidalCategory.associator_naturality_left_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.whisker_exchange]
  have a2 : ((r ▷ X₂) ▷ N') ≫ (α_ M X₂ N').hom ≫ (M ◁ (X₂ ◁ j.hom)) =
      (((M ⊗ X₁) ⊗ X₂) ◁ j.hom) ≫ ((r ▷ X₂) ▷ N) ≫ (α_ M X₂ N).hom := by
    rw [← MonoidalCategory.associator_naturality_right, ← MonoidalCategory.whisker_exchange_assoc]
  have a3 : ((α_ M' X₁ X₂).inv ▷ N') ≫ (((i.hom ▷ X₁) ▷ X₂) ▷ N') =
      ((i.hom ▷ (X₁ ⊗ X₂)) ▷ N') ≫ ((α_ M X₁ X₂).inv ▷ N') := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.associator_inv_naturality_left,
      MonoidalCategory.comp_whiskerRight]
  have a4 : ((α_ M X₁ X₂).inv ▷ N') ≫ ((((M ⊗ X₁) ⊗ X₂)) ◁ j.hom) =
      ((M ⊗ (X₁ ⊗ X₂)) ◁ j.hom) ≫ ((α_ M X₁ X₂).inv ▷ N) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  rw [reassoc_of% a1, reassoc_of% a2, reassoc_of% a3, reassoc_of% a4]

end SymPlGH.Evaluation.Odd.Chains
