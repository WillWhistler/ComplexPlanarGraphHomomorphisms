module

public import SymPlGH.Decision.Spaces.Pair.LetterActionBends

/-!
# The mirror law of a pair of one-letter actions by one element of the middle pair (Section 15)

See Lemma 15.17 (the right action of the lifted opposite is the turned
left action) and Section 15 (the mates of the actions on a piece and on its dual piece).

For an exact pairing `(X, Y)` and an element `u : 𝟙 ⟶ X ⊗ Y` of the middle pair, the left action of `u` on `X` and
its right action on `Y` are mates (`rightAdjointMate_elementActL`). When the right action is self-adjoint, it is the
adjoint of the mate of the left action (`mirror_of_element`): the mirror law of the turned actions at one letter.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The left action of an element `u : 𝟙 ⟶ X ⊗ Y` on `X`**: `u` beside `X`, then the evaluation of its last letter
with `X`. -/
def elementActL (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) : X ⟶ X :=
  (λ_ X).inv ≫ (u ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom

/-- **The right action of an element `u : 𝟙 ⟶ X ⊗ Y` on `Y`**: `Y` beside `u`, then the evaluation of `Y` with its
first letter. -/
def elementActR (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) : Y ⟶ Y :=
  (ρ_ Y).inv ≫ (Y ◁ u) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y) ≫ (λ_ Y).hom

/-- **The mate of the left action of an element on `X` is its right action on `Y`.** -/
theorem rightAdjointMate_elementActL (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) :
    letI : HasRightDual X := ⟨Y⟩
    (elementActL X Y u)ᘁ = elementActR X Y u := by
  let _ : HasRightDual X := ⟨Y⟩
  have h := rightAdjointMate_unitAct X Y u (𝟙 (𝟙_ C))
  have e1 : (λ_ X).inv ≫ (𝟙 (𝟙_ C) ▷ X) ≫ chartActL X Y u = elementActL X Y u := by
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp, chartActL, elementActL]
  have e2 : (ρ_ Y).inv ≫ (Y ◁ 𝟙 (𝟙_ C)) ≫ chartActR X Y u = elementActR X Y u := by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, chartActR, elementActR]
  rw [← e1, ← e2]
  exact h

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end SymPlGH.Decision.Spaces.Pair
