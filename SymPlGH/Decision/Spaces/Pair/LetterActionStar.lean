module

public import SymPlGH.Decision.Spaces.Pair.LetterActionMirrors

/-!
# The adjoint of the right action of an element of the middle pair (Lemma 15.17)

See Lemma 15.17 (the right action of the lifted opposite is `ℓ r⁻¹`,
a `*`-action).

For an exact pairing `(X, Y)` in a dagger monoidal category, the adjoint of the right action of an element
`u : 𝟙 ⟶ X ⊗ Y` on `Y` is the map `y ↦ (1 ⊗ u†)(ε† ⊗ y)` (`adjoint_elementActR`). The action is self-adjoint exactly
when this map is the action itself (`elementActR_adjoint_eq_of_star`): the `*`-law of the element.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The starred right action of an element** `u : 𝟙 ⟶ X ⊗ Y` on `Y`: the adjoint of the evaluation beside `Y`, then
the adjoint of `u` on the last two letters. -/
def elementActRStar (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) : Y ⟶ Y :=
  (λ_ Y).inv ≫ (d.adjoint (ε_ X Y) ▷ Y) ≫ (α_ Y X Y).hom ≫ (Y ◁ d.adjoint u) ≫ (ρ_ Y).hom

/-- **The adjoint of the right action of an element is its starred right action.** -/
theorem adjoint_elementActR (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) :
    d.adjoint (elementActR X Y u) = elementActRStar d X Y u := by
  have hl : d.adjoint (λ_ Y).hom = (λ_ Y).inv := d.adjoint_leftUnitor Y
  have hr : d.adjoint (ρ_ Y).inv = (ρ_ Y).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have ha : d.adjoint (α_ Y X Y).inv = (α_ Y X Y).hom := by rw [← d.adjoint_associator, d.adjoint_adjoint]
  simp only [elementActR, elementActRStar, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hl, hr, ha,
    Category.assoc]

/-- **The right action of an element is self-adjoint under its `*`-law** (Lemma 15.17): when the starred right action is
the action. -/
theorem elementActR_adjoint_eq_of_star (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y)
    (hstar : elementActRStar d X Y u = elementActR X Y u) :
    d.adjoint (elementActR X Y u) = elementActR X Y u :=
  (adjoint_elementActR d X Y u).trans hstar

end SymPlGH.Decision.Spaces.Pair
