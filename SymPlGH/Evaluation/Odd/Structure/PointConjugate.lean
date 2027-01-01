module

public import SymPlGH.Evaluation.Odd.Structure.PointReduced

/-!
# The adjoint of a left multiplication is a left multiplication (Lemma 15.17, dagger Frobenius algebras)

Lemma 15.17 (`J` is a special dagger Frobenius algebra), Lemma 15.16.

For a unital product `m` with unit `η` on `A` satisfying the Frobenius law
`(1 ⊗ m†) α⁻¹ (m ⊗ 1) = m m†`, the adjoint of the left multiplication `L_x` of a point is a map of right modules
(`adjoint_ptAct_rightLinear`, from the mirrored Frobenius law `frobenius_mirror_of`), hence the left multiplication of
the conjugate point `x* := η L_x†` (`adjoint_ptAct`): the premise of `red_on_of_adjoint_points`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S] {A : S} (m : A ⊗ A ⟶ A) (η : 𝟙_ S ⟶ A) (D : MonoidalDagger S)

/-- **The mirrored Frobenius law**, the adjoint of the Frobenius law. -/
theorem frobenius_mirror_of (hfrob : (A ◁ D.adjoint m) ≫ (α_ A A A).inv ≫ (m ▷ A) = m ≫ D.adjoint m) :
    (D.adjoint m ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ m) = m ≫ D.adjoint m := by
  have h := congrArg D.adjoint hfrob
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, D.adjoint_whiskerLeft,
    D.adjoint_whiskerRight] at h
  have ha : D.adjoint (α_ A A A).inv = (α_ A A A).hom := by
    rw [← D.adjoint_adjoint (α_ A A A).hom, D.adjoint_associator]
  rw [ha, D.adjoint_adjoint] at h
  simpa only [Category.assoc] using h

/-- **The adjoint of a left multiplication is a map of right modules**, for the Frobenius law. -/
theorem adjoint_ptAct_rightLinear (hfrob : (A ◁ D.adjoint m) ≫ (α_ A A A).inv ≫ (m ▷ A) = m ≫ D.adjoint m)
    (x : 𝟙_ S ⟶ A) : (D.adjoint (ptAct m x) ▷ A) ≫ m = m ≫ D.adjoint (ptAct m x) := by
  have hL : D.adjoint (ptAct m x) = D.adjoint m ≫ (D.adjoint x ▷ A) ≫ (λ_ A).hom := by
    unfold ptAct
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, ← D.adjoint_leftUnitor, D.adjoint_adjoint,
      Category.assoc]
  rw [hL, ← Category.assoc m, ← frobenius_mirror_of m D hfrob]
  have hc : (α_ A A A).hom ≫ (A ◁ m) ≫ (D.adjoint x ▷ A) ≫ (λ_ A).hom =
      ((D.adjoint x ▷ A) ▷ A) ≫ ((λ_ A).hom ▷ A) ≫ m := by
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
  rw [hc]

end SymPlGH.Evaluation.Odd.Structure
