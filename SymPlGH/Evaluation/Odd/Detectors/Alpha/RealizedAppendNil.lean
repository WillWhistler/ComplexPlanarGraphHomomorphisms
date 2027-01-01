module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A word of four letters beside the empty word (Section 15)

See Section 15.

* `appendIso_nil_conj_four`: **a map of the word `T = W Wᵛ W Wᵛ` beside the empty word, read through the comparison
  of `T ++ []` with `T ⊗ 𝟙`, is the map itself**, between the identifications of `T ++ []` with `T`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

section Coherence

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The comparison of a word of four letters with the word beside the unit, conjugating a map beside the unit, is
the map: a coherence identity. -/
theorem conj_rightUnit_four (a b c e : C) (φ : (a ⊗ (b ⊗ (c ⊗ (e ⊗ (𝟙_ C))))) ⟶ (a ⊗ (b ⊗ (c ⊗ (e ⊗ (𝟙_ C)))))) :
    ((a ◁ ((b ◁ ((c ◁ ((e ◁ (λ_ (𝟙_ C)).inv) ≫ (α_ e (𝟙_ C) (𝟙_ C)).inv)) ≫ (α_ c (e ⊗ (𝟙_ C)) (𝟙_ C)).inv)) ≫ (α_ b
    (c ⊗ (e ⊗ (𝟙_ C))) (𝟙_ C)).inv)) ≫ (α_ a (b ⊗ (c ⊗ (e ⊗ (𝟙_ C)))) (𝟙_ C)).inv) ≫ (φ ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((α_ a (b ⊗
    (c ⊗ (e ⊗ (𝟙_ C)))) (𝟙_ C)).hom ≫ (a ◁ ((α_ b (c ⊗ (e ⊗ (𝟙_ C))) (𝟙_ C)).hom ≫ (b ◁ ((α_ c (e ⊗ (𝟙_ C)) (𝟙_
    C)).hom ≫ (c ◁ ((α_ e (𝟙_ C) (𝟙_ C)).hom ≫ (e ◁ (λ_ (𝟙_ C)).hom)))))))) = φ := by
  monoidal

end Coherence

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **A map of the word `W Wᵛ W Wᵛ` beside the empty word, read through the comparison, is the map itself.** -/
theorem appendIso_nil_conj_four (T : List Bool) (hT : T = [true, false, true, false])
    (φ : D.wordObj T ⟶ D.wordObj T) :
    (D.appendIso T []).hom ≫ (φ ⊗ₘ 𝟙 (D.wordObj [])) ≫ (D.appendIso T []).inv =
      eqToHom (congrArg D.wordObj (List.append_nil T)) ≫ φ ≫
        eqToHom (congrArg D.wordObj (List.append_nil T)).symm := by
  subst hT
  exact (conj_rightUnit_four (D.letter true) (D.letter false) (D.letter true) (D.letter false) φ).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end SymPlGH.Evaluation.Odd.Chains.ChainData
