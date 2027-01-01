module

public import SymPlGH.Evaluation.Odd.Chains.EndPairMid

/-!
# The right action of `E = M ⊗ Mᵛ` on `Mᵛ` is a dagger action (Lemma 15.17)

See Lemmas 15.17 and 15.16.

* `EndAlgebra.rightAct_adjoint`: for a unit `u : 𝟙 → M ⊗ Mᵛ` with the snake identity on `Mᵛ`, **the adjoint of the
  right action `rightAct` inserts the copairing `u ≫ mul*` of `E` and acts on its first leg**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d)

private theorem adj_assoc_inv' (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

private theorem adj_leftUnitor_inv' (X : C) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- **The right action of `E` on `Mᵛ` is a dagger action** for the copairing `u ≫ mul*` of a unit `u` with the snake
identity on `Mᵛ`. -/
theorem rightAct_adjoint (u : 𝟙_ C ⟶ A.M ⊗ A.Md)
    (hsd : (ρ_ A.Md).inv ≫ (A.Md ◁ u) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom = 𝟙 A.Md) :
    d.adjoint A.rightAct = (ρ_ A.Md).inv ≫ (A.Md ◁ (u ≫ d.adjoint A.mul)) ≫
      (α_ A.Md (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ (A.rightAct ▷ (A.M ⊗ A.Md)) := by
  have ex : ((A.Md ⊗ A.M) ◁ d.adjoint A.ev) ≫ (A.ev ▷ (A.Md ⊗ A.M)) =
      (A.ev ▷ 𝟙_ C) ≫ (𝟙_ C ◁ d.adjoint A.ev) :=
    MonoidalCategory.whisker_exchange A.ev (d.adjoint A.ev)
  have l : (ρ_ A.Md).inv ≫ (A.Md ◁ (u ≫ d.adjoint A.mul)) ≫
      (α_ A.Md (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ (A.rightAct ▷ (A.M ⊗ A.Md)) =
      𝟙 A.Md ⊗≫ (A.Md ◁ u) ⊗≫
        ((((A.Md ⊗ A.M) ◁ d.adjoint A.ev) ≫ (A.ev ▷ (A.Md ⊗ A.M))) ▷ A.Md) ⊗≫ 𝟙 (A.Md ⊗ (A.M ⊗ A.Md)) := by
    unfold mul rightAct
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adj_assoc_inv', d.adjoint_leftUnitor]
    monoidal
  have r : 𝟙 A.Md ⊗≫ (A.Md ◁ u) ⊗≫ (((A.ev ▷ 𝟙_ C) ≫ (𝟙_ C ◁ d.adjoint A.ev)) ▷ A.Md) ⊗≫
      𝟙 (A.Md ⊗ (A.M ⊗ A.Md)) =
      ((ρ_ A.Md).inv ≫ (A.Md ◁ u) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom) ≫
        (λ_ A.Md).inv ≫ (d.adjoint A.ev ▷ A.Md) ≫ (α_ A.Md A.M A.Md).hom := by
    monoidal
  rw [l, ex, r, hsd, Category.id_comp]
  unfold rightAct
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, adj_assoc_inv', d.adjoint_leftUnitor, Category.assoc]

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
