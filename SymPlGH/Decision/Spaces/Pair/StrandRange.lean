module

public import SymPlGH.Decision.Spaces.Pair.StrandDetector

/-!
# A detector range on the grade-zero pairs of the strand

See Sections 43 and 17.

If the detector object of `x₀` maps isometrically into `A A` by a natural `e` with `e^* (proj x₀) e`
the grade-zero pairs `Σ_a Π_a ⊗ Π_(-a)` of the strand, the detector range `R.letter x₀` includes
isometrically onto the grade-zero pairs of the strand in `Tc` (`exists_strandRangeι`). These are the
hypotheses `ι`, `iso` and `range` of `strand_detectorPairData`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- The underlying arrow of an arrow between self-adjoint ranges of `Tc`, as an additive map. -/
def tcRangeUnderlying (X Y : TargetRanges (tcDagger Xs gens)) :
    (X ⟶ Y) →+ (X.obj.X.obj.obj ⟶ Y.obj.X.obj.obj) where
  toFun f := f.hom.f.hom.hom
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Maps of target ranges of the natural component with the same underlying map are equal. -/
theorem tcRange_hom_ext {X Y : TargetRanges (tcDagger Xs gens)} {f g : X ⟶ Y}
    (h : f.hom.f.hom.hom = g.hom.f.hom.hom) : f = g :=
  DaggerKaroubi.underlying_injective _ (tc_hom_ext h)

end SymPlGH.Decision.Spaces.Pair
