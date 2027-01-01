module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# The realization of maps of words over a realized alphabet takes tensor products to tensor products

Section 15 (the realisation of a lift `X` at the first pair of slots of `K` is
`X^1 := F_B(U X)`; the structural maps lift to the transported objects), Lemma 15.16
(the realized alphabets).

For an alphabet realized in the words of a chain (`Realized`), the realization word of a tensor product of words is
the concatenation of the realization words, and the inclusion of a tensor product is the tensor product of the
inclusions followed by the inverse of the append isomorphism of the chain. Hence the realization of a tensor product of
two maps of words is the tensor product of their realizations, conjugated by the append isomorphisms
(`Realized.realize_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization takes tensor products to tensor products**, conjugated by the append isomorphisms of the
realization words. -/
theorem realize_tensor {U U' V V' : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj U')
    (h : aread A.obj V ⟶ aread A.obj V') :
    A.realize (U := FreeMonoidalCategory.tensor U V) (V := FreeMonoidalCategory.tensor U' V') (g ⊗ₘ h) =
      (D.appendIso (A.rword U) (A.rword V)).hom ≫ (A.realize g ⊗ₘ A.realize h) ≫
        (D.appendIso (A.rword U') (A.rword V')).inv := by
  show d.adjoint ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ≫ (g ⊗ₘ h) ≫
      ((A.rincl U' ⊗ₘ A.rincl V') ≫ (D.appendIso _ _).inv) = _
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, realize]

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
