module

public import SymPlGH.Evaluation.Odd.Detectors.CentralReduction
public import SymPlGH.Evaluation.Odd.Structure.CornerPointIdeal

/-!
# A central idempotent point of a range algebra of the detector ranges, read in the ambient (Lemma 15.17)

Lemma 15.17 (the inclusion of the units of the diagonal ideals is a central idempotent by
the product computation), Section 44 (central maps of the detector ranges, read in the ambient).

For a range Frobenius algebra `B` of the self-adjoint ranges of `Tc` on the reading of a word whose projection is
the identity in the ambient, a point `p` of the ambient carrier natural for every detector is a point of the reading
(`DetectorRanges.ambPt`). **Its laws as a central idempotent point with a braided commutative ideal hold when they hold
in the ambient** (`DetectorRanges.pointIdeal_of_amb`): the commutation with the cabled passages, the support, the
equality of the left and the right products, idempotence, the square of the left product fixed by the cabled
self-crossing before the product, and the unit a map out of the point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

namespace DetectorRanges

variable (R : DetectorRanges Xs gens) {W : Word Ξ}

/-- **A point of the ambient carrier natural for every detector, as a point of the reading of a word** whose
projection is the identity. -/
def ambPt (hW : R.projW W = 𝟙 _) (p : 𝟙_ C ⟶ rangeCarrier (real R.letter W)) (hpN : ∀ x, (Xs x).Natural p) :
    real R.letter .empty ⟶ real R.letter W :=
  RangeMaps.rangeHom (A := real R.letter .empty) (B := real R.letter W) (ObjectProperty.homMk ⟨p, hpN⟩) (by
    apply (tcObj Xs gens).ι.map_injective
    apply WideSubcategory.hom_ext
    change 𝟙 (𝟙_ C) ≫ p ≫ R.projW W = p
    rw [hW, Category.id_comp, Category.comp_id])

/-- **The laws of a central idempotent point with a braided commutative ideal hold when they hold in the
ambient** (Lemma 15.17). -/
theorem pointIdeal_of_amb (B : RangeFrobenius (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) (real R.letter W))
    (hW : R.projW W = 𝟙 _) (p : 𝟙_ C ⟶ rangeCarrier (real R.letter W)) (hpN : ∀ x, (Xs x).Natural p)
    (hpc : ∀ T : C, (p ▷ T) ≫ R.ambCable W T = R.ambCable .empty T ≫ (T ◁ p))
    (hpe : p ≫ rangeUnd B.e = p)
    (hc : (λ_ _).inv ≫ (p ▷ _) ≫ rangeUnd B.mul = (ρ_ _).inv ≫ (_ ◁ p) ≫ rangeUnd B.mul)
    (hxx : p ≫ (λ_ _).inv ≫ (p ▷ _) ≫ rangeUnd B.mul = p)
    (hcomm : (((λ_ _).inv ≫ (p ▷ _) ≫ rangeUnd B.mul) ⊗ₘ ((λ_ _).inv ≫ (p ▷ _) ≫ rangeUnd B.mul)) ≫
        rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W)) ≫ rangeUnd B.mul =
      (((λ_ _).inv ≫ (p ▷ _) ≫ rangeUnd B.mul) ⊗ₘ ((λ_ _).inv ≫ (p ▷ _) ≫ rangeUnd B.mul)) ≫ rangeUnd B.mul)
    (s : real R.letter W ⟶ real R.letter W) (hunit : rangeUnd B.unit = p ≫ rangeUnd s) :
    ∃ w : real R.letter .empty ⟶ real R.letter W,
      IsCentral R.tcRangeCentralLetters (U := .empty) (W := W) w ∧ w ≫ B.e = w ∧
      B.wordPointL w = B.wordPointR w ∧ w ≫ B.wordPointL w = w ∧
      ((B.wordPointL w ⊗ₘ B.wordPointL w) ≫ R.tcRangeCentralLetters.crossing W (real R.letter W) ≫ B.mul =
        (B.wordPointL w ⊗ₘ B.wordPointL w) ≫ B.mul) ∧
      ∃ s' : real R.letter W ⟶ real R.letter W, B.unit = w ≫ s' := by
  have hL : rangeUnd (B.wordPointL (R.ambPt hW p hpN)) = (λ_ _).inv ≫ (p ▷ _) ≫ rangeUnd B.mul := by
    change (R.projW W ≫ (λ_ _).inv) ≫ (p ⊗ₘ R.projW W) ≫ rangeUnd B.mul = _
    rw [hW, Category.id_comp, ← MonoidalCategory.tensorHom_id]
  have hR : rangeUnd (B.wordPointR (R.ambPt hW p hpN)) = (ρ_ _).inv ≫ (_ ◁ p) ≫ rangeUnd B.mul := by
    change (R.projW W ≫ (ρ_ _).inv) ≫ (R.projW W ⊗ₘ p) ≫ rangeUnd B.mul = _
    rw [hW, Category.id_comp, ← MonoidalCategory.id_tensorHom]
  refine ⟨R.ambPt hW p hpN, R.isCentral_of_ambient _ hpc, DetectorRanges.und_injective hpe,
    DetectorRanges.und_injective (hL.trans (hc.trans hR.symm)), DetectorRanges.und_injective ?_,
    DetectorRanges.und_injective ?_, s, DetectorRanges.und_injective hunit⟩
  · change p ≫ rangeUnd (B.wordPointL (R.ambPt hW p hpN)) = p
    rw [hL]
    exact hxx
  · change (rangeUnd (B.wordPointL (R.ambPt hW p hpN)) ⊗ₘ rangeUnd (B.wordPointL (R.ambPt hW p hpN))) ≫
        rangeUnd (R.tcRangeCentralLetters.crossing W (real R.letter W)) ≫ rangeUnd B.mul =
      (rangeUnd (B.wordPointL (R.ambPt hW p hpN)) ⊗ₘ rangeUnd (B.wordPointL (R.ambPt hW p hpN))) ≫ rangeUnd B.mul
    rw [hL]
    exact hcomm

end DetectorRanges

end SymPlGH.Decision.Spaces.Pair
