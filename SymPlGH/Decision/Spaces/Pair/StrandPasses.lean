module

public import SymPlGH.Decision.Spaces.Pair.StrandDetector
public import SymPlGH.Decision.Compile.Bal.CornerShape

/-!
# The simple unit passes the strand

See Lemma 43.6 (the pair criterion: naturality at `o` gives `o Z=Z o` for a central
object, so no intermediate terms are lost; one works on a connected component of the unit, joining two
simple units when there is a nonzero object between them. This restriction is monoidal), as used in
Section 43.

A closed map `f` of the ambient has equal left and right actions on the object of a detector whose
passage is natural at `f` (`detector_lact_eq_ract`); every closed map of `Tc` is natural for every
detector. If a closed map `o` of `Tc` has equal actions on the strand in the ambient, it has equal actions
on the strand in the self-adjoint ranges of `Tc` (`strand_lact_eq_ract`), which is the hypothesis `hA` of
`strand_detectorPairData`. In particular this holds when the strand's passage is one of the detectors.

A detector with zero range projection gives a letter whose compression is realized by the empty
bimodule (`zeroLetter_card`), so such passages add no size to the central letters.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- **A closed map natural for a detector acts equally on both sides of its object.** -/
theorem detector_lact_eq_ract (D : DetectorPassage d) {f : 𝟙_ C ⟶ 𝟙_ C} (hf : D.Natural f) :
    lact f D.obj = ract f D.obj :=
  lact_eq_ract f D.pass hf D.unit

/-- **The simple unit passes the strand in `Tc`** when it does so in the ambient. -/
theorem strand_lact_eq_ract (A : FrobeniusAlgebra d) (hm : ∀ x, (Xs x).Natural A.mul)
    (hu : ∀ x, (Xs x).Natural A.unit) (h : tcObj Xs gens ⟨A.obj⟩)
    (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    (hpass : lact o.hom.hom A.obj = ract o.hom.hom A.obj) :
    lact (unitK (tcDagger Xs gens) o) (incl (tcDagger Xs gens) (strandTc A hm hu h).obj) =
      ract (unitK (tcDagger Xs gens) o) (incl (tcDagger Xs gens) (strandTc A hm hu h).obj) := by
  apply DaggerKaroubi.underlying_injective
  change (𝟙 _ ≫ (λ_ _).inv) ≫ (o ⊗ₘ 𝟙 _) ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ _).hom) =
    (𝟙 _ ≫ (ρ_ _).inv) ≫ (𝟙 _ ⊗ₘ o) ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom)
  simp only [Category.id_comp, tensorHom_id, id_tensorHom, id_whiskerRight]
  exact tc_hom_ext hpass

attribute [local instance] Corner.monoidal

/-- **A detector with zero range projection gives an empty realized letter.** -/
theorem zeroLetter_card (R : DetectorRanges Xs gens)
    {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
    [Fact (UnitProj (tcDagger Xs gens) o)]
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : SymPlGH.Evaluation.Odd.Chains.RefFrobenius K}
    (G : BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F) {x : Ξ} (hx : R.proj x = 0) :
    Fintype.card (G.obj (cmp o (R.letter x))).bim.ι = 0 := by
  have h1 : 𝟙 (R.letter x) = 0 := by
    apply DaggerKaroubi.underlying_injective
    exact tc_hom_ext hx
  have h2 : 𝟙 (cmp o (R.letter x)) = 0 := by
    apply ObjectProperty.hom_ext
    change 𝟙 (cmpRange o (R.letter x)) = 0
    rw [← cmpι_iso (R.letter x), ← Category.comp_id (cmpι o (R.letter x)), h1]
    simp
  apply SymPlGH.Decision.Compile.Bal.card_eq_zero_of_id
  rw [← G.map_id, h2, map_zero]

end SymPlGH.Decision.Spaces.Pair
