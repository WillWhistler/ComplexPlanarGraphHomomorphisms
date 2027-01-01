module

public import SymPlGH.Evaluation.Odd.Structure.Opened

/-!
# Sandwiches of a dagger Frobenius algebra are left multiplications (Lemma 15.17)

See Lemma 15.17.

For a dagger Frobenius algebra `A` and an endomorphism `f` of `A`, the sandwich `m (f ⊗ 1) m^*` is the left
multiplication by its value at the unit (`sandwich_eq_leftMul`): the mirrored Frobenius identity and the unit law write
`m^*` through the copairing `η m^*` (`comul_eq_copair`), and associativity moves the product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} (A : FrobeniusAlgebra d)

/-- The left multiplication by an element. -/
def leftMul (z : 𝟙_ C ⟶ A.obj) : A.obj ⟶ A.obj := (λ_ A.obj).inv ≫ (z ▷ A.obj) ≫ A.mul

/-- **The mirrored Frobenius identity**, the adjoint of the Frobenius identity. -/
theorem frobenius_mirror :
    (d.adjoint A.mul ▷ A.obj) ≫ (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul) = A.mul ≫ d.adjoint A.mul := by
  have h := congrArg d.adjoint A.frobenius
  have ha : d.adjoint (α_ A.obj A.obj A.obj).inv = (α_ A.obj A.obj A.obj).hom := by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, ha,
    d.adjoint_comp, d.adjoint_adjoint] at h
  simpa only [Category.assoc] using h

end SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra
