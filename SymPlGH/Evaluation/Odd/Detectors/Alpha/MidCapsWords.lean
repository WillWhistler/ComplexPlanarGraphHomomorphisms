module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Chains.ShoreRealizeMul

/-!
# The middle caps of two words `Wᵛ W Wᵛ W` (Section 15)

Lemma 15.16 (the probe realized in the word `Wᵛ W Wᵛ W`; its product read by the middle
caps of two such words).

For a chain datum:

* `midKWords`: **the middle caps of two words `Wᵛ W Wᵛ W`**: the cap `W Wᵛ → 1` of the fourth letter of the first
  word with the first letter of the second, inside the evaluation `Wᵛ W → 1` (the adjoint of the cup) of the third
  letter of the first word with the second letter of the second;
* `pairWords_midKWords`: read through `pairWords`, they are the middle contraction by the nested cap of the cup and
  the adjoint cap;
* `incl_midKWords`: so a realization `r ≫ pairWords` of a probe has its product realized by the middle caps as soon
  as `r` has it under the middle contraction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The cup of the wire as a map of words `[] → [Wᵛ, W]`. -/
abbrev wireCupWord : D.wordObj [] ⟶ D.wordObj [true, false] := D.cup ≫ (D.Wd ◁ (ρ_ D.W).inv)

/-- The adjoint of the cap of the wire as a map of words `[] → [W, Wᵛ]`. -/
abbrev wireCapAdjWord : D.wordObj [] ⟶ D.wordObj [false, true] := d.adjoint D.cap ≫ (D.W ◁ (ρ_ D.Wd).inv)

/-- The inner cap: the fourth letter of the first block with the first letter of the second. -/
abbrev innerCapWord : D.wordObj ([true, false, true] ++ ([false, true] ++ [false, true, false])) ⟶
    D.wordObj ([true, false, true] ++ ([] ++ [false, true, false])) :=
  (D.appendIso [true, false, true] ([false, true] ++ [false, true, false])).hom ≫
    (𝟙 (D.wordObj [true, false, true]) ⊗ₘ
      ((D.appendIso [false, true] [false, true, false]).hom ≫
        (d.adjoint D.wireCapAdjWord ⊗ₘ 𝟙 (D.wordObj [false, true, false])) ≫
        (D.appendIso [] [false, true, false]).inv)) ≫
    (D.appendIso [true, false, true] ([] ++ [false, true, false])).inv

/-- The outer evaluation: the third letter of the first block with the second letter of the second. -/
abbrev outerEvWord : D.wordObj ([true, false] ++ ([true, false] ++ [true, false])) ⟶
    D.wordObj ([true, false] ++ ([] ++ [true, false])) :=
  (D.appendIso [true, false] ([true, false] ++ [true, false])).hom ≫
    (𝟙 (D.wordObj [true, false]) ⊗ₘ
      ((D.appendIso [true, false] [true, false]).hom ≫ (d.adjoint D.wireCupWord ⊗ₘ 𝟙 (D.wordObj [true, false])) ≫
        (D.appendIso [] [true, false]).inv)) ≫
    (D.appendIso [true, false] ([] ++ [true, false])).inv

/-- **The middle caps of two words `Wᵛ W Wᵛ W`.** -/
abbrev midKWords : D.wordObj [true, false, true, false] ⊗ D.wordObj [true, false, true, false] ⟶
    D.wordObj [true, false, true, false] :=
  (D.appendIso [true, false, true, false] [true, false, true, false]).inv ≫ D.innerCapWord ≫ D.outerEvWord

/-- **The middle caps read through `pairWords`** are the middle contraction by the nested cap. -/
theorem pairWords_midKWords :
    (D.pairWords ⊗ₘ D.pairWords) ≫ D.midKWords =
      midKOf (d.adjoint (nestCup D.cup (d.adjoint D.cap))) ≫ D.pairWords := by
  have hr : d.adjoint (ρ_ D.W).inv = (ρ_ D.W).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have hr' : d.adjoint (ρ_ D.Wd).inv = (ρ_ D.Wd).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have hcw : d.adjoint D.wireCupWord = (D.Wd ◁ (ρ_ D.W).hom) ≫ d.adjoint D.cup :=
    (d.adjoint_comp _ _).trans (congrArg (· ≫ d.adjoint D.cup)
      ((d.adjoint_whiskerLeft _ _).trans (congrArg (D.Wd ◁ ·) hr)))
  have hca : d.adjoint D.wireCapAdjWord = (D.W ◁ (ρ_ D.Wd).hom) ≫ D.cap :=
    (d.adjoint_comp _ _).trans (congrArg₂ (· ≫ ·)
      ((d.adjoint_whiskerLeft _ _).trans (congrArg (D.W ◁ ·) hr')) (d.adjoint_adjoint _))
  rw [nestCup_adjoint_eq, d.adjoint_adjoint]
  unfold midKWords innerCapWord outerEvWord pairWords midKOf
  rw [hcw, hca]
  simp only [appendIso, appendHom, appendInv, List.cons_append, List.nil_append]
  monoidal

/-- **A realization through `pairWords` whose product is realized by the middle contraction has its product
realized by the middle caps.** -/
theorem incl_midKWords {P : C} (r : P ⟶ (D.Wd ⊗ D.W) ⊗ (D.Wd ⊗ D.W)) (mul : P ⊗ P ⟶ P) (μ : ℂ)
    (hr : (r ⊗ₘ r) ≫ midKOf (d.adjoint (nestCup D.cup (d.adjoint D.cap))) = μ • (mul ≫ r)) :
    ((r ≫ D.pairWords) ⊗ₘ (r ≫ D.pairWords)) ≫ D.midKWords = μ • (mul ≫ r ≫ D.pairWords) := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, D.pairWords_midKWords, ← Category.assoc, hr,
    Linear.smul_comp, Category.assoc]

end SymPlGH.Evaluation.Odd.Chains.ChainData
