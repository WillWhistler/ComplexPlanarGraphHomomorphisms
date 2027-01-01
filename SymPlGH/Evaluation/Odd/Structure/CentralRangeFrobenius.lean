module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges
public import SymPlGH.Evaluation.Symmetric.VacuumLetter

/-!
# A range Frobenius algebra on a central word as a Frobenius algebra of the symmetric family (Lemma 15.16)

The symmetric family of central words and its self-adjoint ranges, and `J′` with its product and unit, a
special dagger Frobenius algebra on its range (Lemma 15.17).

For central letters `Z` of a monoidal dagger category, a range Frobenius algebra `B` on the realization of a word `W`
whose projection, product and unit are central is a range Frobenius algebra of the central words
(`RangeFrobenius.toCentral`: the laws are those of `B`, the central maps being maps of the base). Its algebra of ranges
is a special dagger Frobenius algebra of the self-adjoint ranges of the central words (`RangeFrobenius.centralAlgebra`),
on the range of the projection of `B`, with the product and the unit of `B` as underlying maps
(`und_centralAlgebra_mul`, `und_centralAlgebra_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Λ : Type} {Zl : Λ → C}
  (Z : CentralLetters Zl d)

namespace RangeFrobenius

variable {W : Word Λ} (B : RangeFrobenius d (real Zl W)) (he : IsCentral Z B.e)
  (hm : IsCentral Z (U := .tensor W W) (W := W) B.mul) (hu : IsCentral Z (U := .empty) (W := W) B.unit)

/-- **A range Frobenius algebra with central projection, product and unit on a central word** is a range Frobenius
algebra of the central words. -/
def toCentral : RangeFrobenius (centralDagger Z) (⟨W⟩ : CentralWords Z) where
  e := ⟨B.e, he⟩
  e_idem := WideSubcategory.hom_ext _ B.e_idem
  e_adj := WideSubcategory.hom_ext _ B.e_adj
  mul := ⟨B.mul, hm⟩
  mul_supp := WideSubcategory.hom_ext _ B.mul_supp
  unit := ⟨B.unit, hu⟩
  unit_supp := WideSubcategory.hom_ext _ B.unit_supp
  mul_assoc := WideSubcategory.hom_ext _ B.mul_assoc
  unit_mul := WideSubcategory.hom_ext _ B.unit_mul
  mul_unit := WideSubcategory.hom_ext _ B.mul_unit
  special := WideSubcategory.hom_ext _ B.special
  frobenius := WideSubcategory.hom_ext _ B.frobenius

/-- **The algebra of the range on a central word** in the self-adjoint ranges of the central words. -/
def centralAlgebra : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger (centralDagger Z)) :=
  (B.toCentral Z he hm hu).rFrob

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
