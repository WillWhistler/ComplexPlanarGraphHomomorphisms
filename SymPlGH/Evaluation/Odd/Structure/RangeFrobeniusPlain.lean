module

public import SymPlGH.Evaluation.Odd.Structure.BlockUnits

/-!
# The Frobenius identity on a range in its plain form (Lemma 15.17)

Lemma 15.17 (the product on `J` satisfies the Frobenius identity).

* `frobenius_plain_of_range`: for an idempotent `J` and a product `X` whose inputs and the outputs of whose adjoint
  lie in `J ⊗ J`, the Frobenius identity with `J` on the outer legs gives the plain Frobenius identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The plain Frobenius identity of a product on a range** from the identity with the range on the outer legs. -/
theorem frobenius_plain_of_range {A : C} {J : A ⟶ A} {X : A ⊗ A ⟶ A} (idem : J ≫ J = J)
    (hXin : (J ⊗ₘ J) ≫ X = X) (hYout : d.adjoint X ≫ (J ⊗ₘ J) = d.adjoint X)
    (hF : (J ⊗ₘ d.adjoint X) ≫ ((J ⊗ₘ (J ⊗ₘ J)) ≫ (α_ A A A).inv) ≫ (X ⊗ₘ J) = X ≫ d.adjoint X) :
    (A ◁ d.adjoint X) ≫ (α_ A A A).inv ≫ (X ▷ A) = X ≫ d.adjoint X := by
  have h1 : (J ⊗ₘ d.adjoint X) ≫ (J ⊗ₘ (J ⊗ₘ J)) = J ⊗ₘ d.adjoint X := by
    rw [tensorHom_comp_tensorHom, idem, hYout]
  have hF' : (J ⊗ₘ d.adjoint X) ≫ (α_ A A A).inv ≫ (X ⊗ₘ J) = X ≫ d.adjoint X := by
    calc (J ⊗ₘ d.adjoint X) ≫ (α_ A A A).inv ≫ (X ⊗ₘ J)
        = ((J ⊗ₘ d.adjoint X) ≫ (J ⊗ₘ (J ⊗ₘ J))) ≫ (α_ A A A).inv ≫ (X ⊗ₘ J) := by rw [h1]
      _ = X ≫ d.adjoint X := by rw [← hF]; simp only [Category.assoc]
  have hX1 : (J ▷ A) ≫ X = X := by
    calc (J ▷ A) ≫ X = (J ▷ A) ≫ (J ⊗ₘ J) ≫ X := by rw [hXin]
      _ = ((J ≫ J) ⊗ₘ J) ≫ X := by
          rw [← Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      _ = X := by rw [idem, hXin]
  have hY2 : d.adjoint X ≫ (A ◁ J) = d.adjoint X := by
    calc d.adjoint X ≫ (A ◁ J) = d.adjoint X ≫ (J ⊗ₘ J) ≫ (A ◁ J) := by rw [← Category.assoc, hYout]
      _ = d.adjoint X ≫ (J ⊗ₘ (J ≫ J)) := by
          rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = d.adjoint X := by rw [idem, hYout]
  have w1 : (A ◁ d.adjoint X) ≫ (J ▷ (A ⊗ A)) = (J ▷ A) ≫ (A ◁ d.adjoint X) := whisker_exchange J (d.adjoint X)
  have w2 : ((A ⊗ A) ◁ J) ≫ (X ▷ A) = (X ▷ A) ≫ (A ◁ J) := whisker_exchange X J
  have w3 : ((A ⊗ A) ◁ J) ≫ ((J ▷ A) ▷ A) = ((J ▷ A) ▷ A) ≫ ((A ⊗ A) ◁ J) := whisker_exchange (J ▷ A) J
  rw [← hF']
  calc (A ◁ d.adjoint X) ≫ (α_ A A A).inv ≫ (X ▷ A)
      = (A ◁ (d.adjoint X ≫ (A ◁ J))) ≫ (α_ A A A).inv ≫ (((J ▷ A) ≫ X) ▷ A) := by rw [hY2, hX1]
    _ = (A ◁ d.adjoint X) ≫ ((A ◁ (A ◁ J)) ≫ (α_ A A A).inv) ≫ ((J ▷ A) ▷ A) ≫ (X ▷ A) := by
        rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]; simp only [Category.assoc]
    _ = (A ◁ d.adjoint X) ≫ (α_ A A A).inv ≫ (((A ⊗ A) ◁ J) ≫ ((J ▷ A) ▷ A)) ≫ (X ▷ A) := by
        rw [associator_inv_naturality_right]; simp only [Category.assoc]
    _ = (A ◁ d.adjoint X) ≫ ((α_ A A A).inv ≫ ((J ▷ A) ▷ A)) ≫ (((A ⊗ A) ◁ J) ≫ (X ▷ A)) := by
        rw [w3]; simp only [Category.assoc]
    _ = ((A ◁ d.adjoint X) ≫ (J ▷ (A ⊗ A))) ≫ (α_ A A A).inv ≫ (X ▷ A) ≫ (A ◁ J) := by
        rw [← associator_inv_naturality_left, w2]; simp only [Category.assoc]
    _ = (J ⊗ₘ d.adjoint X) ≫ (α_ A A A).inv ≫ (X ⊗ₘ J) := by
        rw [w1, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]

end SymPlGH.Evaluation.Odd.Structure
