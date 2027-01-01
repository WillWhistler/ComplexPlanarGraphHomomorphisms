module

public import SymPlGH.Decision.Spaces.Pair.FrobeniusDual
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent

/-!
# Frobenius objects of the natural component and their self-duality in a corner

See Section 44.

* `frobeniusToNatural`: a special dagger Frobenius algebra of the ambient whose product and unit
  satisfy the naturality equation for every detector is one of the natural category.
* `frobeniusToComponent`: a Frobenius algebra of the natural category on an object of the
  component `Tc` is one of `Tc`.
* `componentSelfDual`: the compression to a unit projection `o` of `Tc` of such an algebra is self-dual
  (the hypothesis `selfDual` of the pair criterion, Lemma 43.6, for the compressed chains).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}

/-- **A Frobenius algebra with natural structure maps is one of the natural category** (Section 44). -/
def frobeniusToNatural (A : FrobeniusAlgebra d) (hm : ∀ x, (Xs x).Natural A.mul)
    (hu : ∀ x, (Xs x).Natural A.unit) : FrobeniusAlgebra (naturalDagger Xs) where
  obj := ⟨A.obj⟩
  mul := ⟨A.mul, hm⟩
  unit := ⟨A.unit, hu⟩
  mul_assoc := WideSubcategory.hom_ext _ A.mul_assoc
  unit_mul := WideSubcategory.hom_ext _ A.unit_mul
  mul_unit := WideSubcategory.hom_ext _ A.mul_unit
  special := WideSubcategory.hom_ext _ A.special
  frobenius := WideSubcategory.hom_ext _ A.frobenius

variable {gens : Set (NaturalCat Xs)}

/-- **A Frobenius algebra of the natural category on an object of `Tc` is one of `Tc`.** -/
def frobeniusToComponent (A : FrobeniusAlgebra (naturalDagger Xs)) (h : tcObj Xs gens A.obj) :
    FrobeniusAlgebra (tcDagger Xs gens) where
  obj := ⟨A.obj, h⟩
  mul := ObjectProperty.homMk A.mul
  unit := ObjectProperty.homMk A.unit
  mul_assoc := ObjectProperty.hom_ext _ A.mul_assoc
  unit_mul := ObjectProperty.hom_ext _ A.unit_mul
  mul_unit := ObjectProperty.hom_ext _ A.mul_unit
  special := ObjectProperty.hom_ext _ A.special
  frobenius := ObjectProperty.hom_ext _ A.frobenius

attribute [local instance] Corner.monoidal

variable {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
  [Fact (UnitProj (tcDagger Xs gens) o)]

/-- **The compressed chain is self-dual** (Section 44): for a Frobenius algebra of the ambient with natural
product and unit on a generated object, its range in `Tc` compressed by `o` is self-dual. -/
@[instance_reducible]
def componentSelfDual (A : FrobeniusAlgebra d) (hm : ∀ x, (Xs x).Natural A.mul)
    (hu : ∀ x, (Xs x).Natural A.unit) (h : tcObj Xs gens ⟨A.obj⟩) :
    ExactPairing (cmp o (incl (tcDagger Xs gens) (frobeniusToComponent (frobeniusToNatural A hm hu) h).obj))
      (cmp o (incl (tcDagger Xs gens) (frobeniusToComponent (frobeniusToNatural A hm hu) h).obj)) :=
  cornerFrobeniusPairing (frobeniusToComponent (frobeniusToNatural A hm hu) h)

end SymPlGH.Decision.Spaces.Pair
