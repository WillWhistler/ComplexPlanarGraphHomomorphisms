module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRangeActual
public import SymPlGH.Evaluation.Odd.Fine.HostTwist

/-!
# The middle exchange of range-actual maps is range-actual (Lemma 15.16)

Lemma 15.16 (composites of actual maps are actual; a supported actual map is the restriction of an
actual map to the ranges of actual orthogonal projections; the twisted product of
the fine host).

The middle exchange `twist A B φ = α (1 ⊗ (α⁻¹ (φ ⊗ 1) α)) α⁻¹` through a range-actual `φ` is range-actual for the
tensor ranges (`RangeActual.twist`), from the closure of the range-actual maps under composition, tensor products and
the associators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)}

/-- **The middle exchange through a range-actual map is range-actual.** -/
theorem RangeActual.twist {A B X Y X' Y' : C} (rA : ReadWords.RangeLetterData act₀ A)
    (rB : ReadWords.RangeLetterData act₀ B) (rX : ReadWords.RangeLetterData act₀ X)
    (rY : ReadWords.RangeLetterData act₀ Y) (rX' : ReadWords.RangeLetterData act₀ X')
    (rY' : ReadWords.RangeLetterData act₀ Y') {φ : X ⊗ Y ⟶ Y' ⊗ X'}
    (hφ : RangeActual act₀ (rangeTensor act₀ rX rY) (rangeTensor act₀ rY' rX') φ) :
    RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ rA rX) (rangeTensor act₀ rY rB))
      (rangeTensor act₀ (rangeTensor act₀ rA rY') (rangeTensor act₀ rX' rB)) (Fine.twist A B φ) := by
  have inner := ((RangeActual.assoc_inv rX rY rB).comp (hφ.tensor (RangeActual.id rB))).comp
    (RangeActual.assoc_hom rY' rX' rB)
  refine (((RangeActual.assoc_hom rA rX (rangeTensor act₀ rY rB)).comp
    ((RangeActual.id rA).tensor inner)).comp (RangeActual.assoc_inv rA rY' (rangeTensor act₀ rX' rB))).congr ?_
  simp only [Fine.twist, Category.assoc]

end SymPlGH.Evaluation.Odd.Record
