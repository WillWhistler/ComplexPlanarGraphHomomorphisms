module

public import SymPlGH.Tensor.Symmetry.MatchFunctor

/-!
# The matching functor is a strict braided monoidal functor

Theorem 13.32: the functor from ordinary matching diagrams is central by the symmetry
in `𝒯`. The object of a juxtaposed word is the tensor product of the objects, so the tensor
comparison is the identity (`matchCoreMonoidal`); the functor preserves the associator and unitors
and carries the swaps of words to the symmetry, so it is braided (`matchFunctorBraided`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces

universe u v

variable {I : Type} {n : I → ℕ}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} {D : ExchangedDuals V} {d : MonoidalDagger C} (h : MatchHyp n D d)

/-- **The strict tensor structure** of the matching functor. -/
def matchCoreMonoidal : (matchFunctor n D d h).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X' := by
    erw [Category.comp_id, Category.id_comp]
    exact (mf_whiskerRight h f X').symm
  μIso_hom_natural_right X' f := by
    erw [Category.comp_id, Category.id_comp]
    exact (mf_whiskerLeft h X' f).symm
  associativity X Y Z := by
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    exact mf_assoc h X Y Z
  left_unitality X := by
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    exact (mf_unitL h X).symm
  right_unitality X := by
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact (mf_unitR h X).symm

/-- The matching functor is monoidal. -/
instance matchFunctorMonoidal : (matchFunctor n D d h).Monoidal :=
  (matchCoreMonoidal h).toMonoidal

/-- The matching functor has identity tensorator. -/
theorem matchFunctor_μ (X Y : Obj (matchAlphabet n)) :
    Functor.LaxMonoidal.μ (matchFunctor n D d h) X Y = 𝟙 _ := rfl

/-- **The matching functor is braided**: it carries the swaps of words to the symmetry. -/
instance matchFunctorBraided : (matchFunctor n D d h).Braided where
  braided X Y := by
    rw [matchFunctor_μ, matchFunctor_μ]
    erw [Category.id_comp, Category.comp_id]
    exact mf_braid h X.word Y.word

end SymPlGH.Tensor.Symmetry
