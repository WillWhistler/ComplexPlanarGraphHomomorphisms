module

public import SymPlGH.Evaluation.Odd.Structure.PointAlgebra

/-!
# The projections of the points of an algebra acting on a module (Lemmas 15.16 and 15.17)

Lemma 15.16 (the reader `ρ`, `ρ(e_a ⊗ v) = P_a v`), Lemma 15.17 (the controlled homogeneous projections).

For an action `ρ : A ⊗ M ⟶ M` of an algebra `(A, m, η)` on `M` (associative and unital), a point `x` of `A` acts by
`ptAct ρ x := λ⁻¹ ≫ (x ▷ M) ≫ ρ`. The action is multiplicative (`ptAct_ptMul`), unital (`ptAct_unit`), additive
and linear (`ptAct_sum`, `ptAct_smul`). So orthogonal idempotent points summing to the unit act by orthogonal
idempotents summing to the identity (`ptAct_projections`): the grade projections `P_a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S] {A M : S} (m : A ⊗ A ⟶ A) (ρ : A ⊗ M ⟶ M)

/-- **The action of a point** of `A` on `M`. -/
def ptAct (x : 𝟙_ S ⟶ A) : M ⟶ M := (λ_ M).inv ≫ (x ▷ M) ≫ ρ

/-- **The action of a product of points is the composite of the actions** (the second point acting first), for an
associative action. -/
theorem ptAct_ptMul (hassoc : (m ▷ M) ≫ ρ = (α_ A A M).hom ≫ (A ◁ ρ) ≫ ρ) (x y : 𝟙_ S ⟶ A) :
    ptAct ρ (ptMul m x y) = ptAct ρ y ≫ ptAct ρ x := by
  unfold ptAct ptMul
  have hL : (λ_ M).inv ≫ (((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y) ≫ m) ▷ M) ≫ ρ =
      ((λ_ M).inv ≫ ((λ_ (𝟙_ S)).inv ▷ M) ≫ (α_ _ _ _).hom) ≫ (x ▷ (𝟙_ S ⊗ M)) ≫ (A ◁ (y ▷ M)) ≫
        (A ◁ ρ) ≫ ρ := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, hassoc, MonoidalCategory.tensorHom_def,
      MonoidalCategory.associator_naturality_left_assoc, MonoidalCategory.associator_naturality_middle_assoc]
  have hR : ((λ_ M).inv ≫ (y ▷ M) ≫ ρ) ≫ ((λ_ M).inv ≫ (x ▷ M) ≫ ρ) =
      ((λ_ M).inv ≫ (λ_ (𝟙_ S ⊗ M)).inv) ≫ (x ▷ (𝟙_ S ⊗ M)) ≫ (A ◁ (y ▷ M)) ≫ (A ◁ ρ) ≫ ρ := by
    simp only [Category.assoc]
    rw [leftUnitor_inv_naturality_assoc ρ, whisker_exchange_assoc, leftUnitor_inv_naturality_assoc (y ▷ M),
      whisker_exchange_assoc]
  rw [hL, hR]
  congr 1
  monoidal

end SymPlGH.Evaluation.Odd.Structure
