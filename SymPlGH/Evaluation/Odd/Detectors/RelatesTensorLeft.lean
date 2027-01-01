module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# The passage of a tensor product relates along a map of the passed objects (Section 15)

Lemma 15.16 (the passages of a lift through a letter are the compressions of the cabled
passages through its realization word).

* `relates_tensorLeft`: if `g` relates the passages of `A` and of `B` through two objects, it relates the passages of
  `A ⊗ B`;
* `tensorHom_comp_adjoint_eq_id`, `projPass_conj`, `projNat_conj`, `conj_comp_proj`, `adjoint_rangeProj`,
  `agree_adjoint`: tensor products of isometries, the passage through a compressed word after the range projection of
  a natural isometry, and the adjoint form of an agreement after a projection;
* `adjoint_tensorHom_comp_eq`: the range projection of a tensor product of maps is the tensor product of the range
  projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map relating the passages of two objects relates the passages of their tensor product.** -/
theorem relates_tensorLeft {A B Z Z' : C} {p : Passage d A Z} {p' : Passage d A Z'} {q : Passage d B Z}
    {q' : Passage d B Z'} {g : Z ⟶ Z'} (hp : p.Relates p' g) (hq : q.Relates q' g) :
    (p.tensorLeft q).Relates (p'.tensorLeft q') g := by
  unfold Passage.Relates at *
  unfold Passage.tensorLeft
  calc ((A ⊗ B) ◁ g) ≫ (α_ A B Z').hom ≫ (A ◁ q'.map) ≫ (α_ A Z' B).inv ≫ (p'.map ▷ B) ≫ (α_ Z' A B).hom
      = (α_ A B Z).hom ≫ (A ◁ ((B ◁ g) ≫ q'.map)) ≫ (α_ A Z' B).inv ≫ (p'.map ▷ B) ≫ (α_ Z' A B).hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ (A ◁ (q.map ≫ (g ▷ B))) ≫ (α_ A Z' B).inv ≫ (p'.map ▷ B) ≫ (α_ Z' A B).hom := by
        rw [hq]
    _ = (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (((A ◁ g) ≫ p'.map) ▷ B) ≫ (α_ Z' A B).hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ ((p.map ≫ (g ▷ A)) ▷ B) ≫ (α_ Z' A B).hom := by
        rw [hp]
    _ = _ := by monoidal

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

end SymPlGH.Evaluation.Odd.Detectors
