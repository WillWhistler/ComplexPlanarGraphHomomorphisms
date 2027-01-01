module

public import SymPlGH.Decision.Spaces.Pair.CornerPair
public import SymPlGH.Decision.Spaces.Pair.NaturalFrobenius
public import SymPlGH.Decision.Spaces.Pair.NaturalDetectorRanges
public import SymPlGH.Decision.Spaces.Pair.StrandPair

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pair data of an opened strand at a simple-unit corner of `Tc`

Section 43 and Lemma 43.6: the pair criterion is applied in detector form over the entire pointed regular
frame, with `P=F(A)` and `Z_P` the range of `1_K ⊗ P_zero` in `F(AA)`, using the free product comparisons; the
aggregate `P_zero` projects onto opposite grades (Section 17); the map `J = 1_K ⊗ √s (P_zero ⊗ 1)(1 ⊗ μ^*)` is
isometric in the physical grade coordinates of Section 17; and the structural half-braiding of `Z_P` is
natural also for the new maps. One works on a connected component of the unit, joining two simple units when
there is a nonzero object between them; this restriction is monoidal.

An opened strand on a unit component (`StrandComponent`) of the ambient, with its product, unit and
grade projections natural for every detector and its object in the natural component `Tc`, is a
Frobenius algebra of `Tc` (`strandTc`) resolved by grades of `Tc` (`strandGrades`). If a detector range
`R.letter x₀` is the range of its grade-zero pairs and the simple unit `o` acts equally on both sides of
the strand, the compressed strand and the compressed detector range carry the pair data of the
criterion (`strand_detectorPairData`); the compressed strand is self-dual (`componentSelfDual`).
-/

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
attribute [local instance] Corner.monoidal

/-- The underlying arrow of an arrow of `Tc`, as an additive map. -/
def tcUnderlying (X Y : NaturalComponent Xs gens) : (X ⟶ Y) →+ (X.obj.obj ⟶ Y.obj.obj) where
  toFun f := f.hom.hom
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Maps of the natural component with the same underlying map are equal. -/
theorem tc_hom_ext {X Y : NaturalComponent Xs gens} {f g : X ⟶ Y} (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _ h)

section Strand

variable (A : FrobeniusAlgebra d) (hm : ∀ x, (Xs x).Natural A.mul) (hu : ∀ x, (Xs x).Natural A.unit)
  (h : tcObj Xs gens ⟨A.obj⟩)

/-- The opened strand as a Frobenius algebra of `Tc`. -/
abbrev strandTc : FrobeniusAlgebra (tcDagger Xs gens) :=
  frobeniusToComponent (frobeniusToNatural A hm hu) h

/-- A natural endomorphism of the strand as an arrow of `Tc`. -/
def strandEnd (f : A.obj ⟶ A.obj) (hf : ∀ x, (Xs x).Natural f) :
    (strandTc A hm hu h).obj ⟶ (strandTc A hm hu h).obj :=
  ObjectProperty.homMk ⟨f, hf⟩

end Strand

variable (R : DetectorRanges Xs gens)
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
  [Fact (UnitProj (tcDagger Xs gens) o)]

end SymPlGH.Decision.Spaces.Pair
