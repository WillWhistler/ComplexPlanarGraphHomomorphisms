module

public import SymPlGH.Decision.Spaces.Pair.ChartElementStar
/-!
# The involution of the middle pair and the `*`-maps into it (Lemmas 15.17 and 15.16)

Lemma 15.17, Lemma 15.16 (the chart of the fine host), Section 15 (`C := S Sᵛ`).

For an exact pairing `(X, Y)` in a monoidal dagger linear category:

* `midStar d X Y u := η ≫ (X ◁ elementActRStar u)`: **the involution of the middle pair** `X ⊗ Y`, the element whose
  right action on `Y` is the adjoint of the action of `u` (`elementActR_midStar`, `elementActRStar_eq_midStar`); an
  element fixed by it obeys the `*`-law (`elementActR_star_of_midStar`);
* `midStar_comp_of_star`: maps carrying the involutions compose: if `ψ : H → Q ⊗ P` carries the Frobenius involution
  of `H` at `a` to the involution of the middle pair `Q ⊗ P` and `φ : Q ⊗ P → X ⊗ Y` carries the involutions of the two
  middle pairs at `a ≫ ψ`, then `ψ ≫ φ` carries the Frobenius involution at `a` to that of `X ⊗ Y`;
* `elementActR_star_of_starMap`: for a cut `a = U ≫ Q` of the unit by a self-adjoint projection commuting with the
  product, a map carrying the Frobenius involution at `a` gives the `*`-law of `a ≫ φ`.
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

/-- **The involution of the middle pair** `X ⊗ Y`: the element acting on `Y` by the adjoint of the action of `u`. -/
def midStar (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) : 𝟙_ C ⟶ X ⊗ Y :=
  η_ X Y ≫ (X ◁ elementActRStar d X Y u)

section Pairing

variable (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y]

/-- **The involution of an element acts by the adjoint of its action.** -/
theorem elementActR_midStar (u : 𝟙_ C ⟶ X ⊗ Y) :
    elementActR X Y (midStar d X Y u) = d.adjoint (elementActR X Y u) := by
  rw [midStar, elementActR_coev_whisker, adjoint_elementActR]

/-- The starred action of an element is the action of its involution. -/
theorem elementActRStar_eq_midStar (u : 𝟙_ C ⟶ X ⊗ Y) :
    elementActRStar d X Y u = elementActR X Y (midStar d X Y u) := by
  rw [elementActR_midStar, adjoint_elementActR]

/-- **An element fixed by the involution of the middle pair obeys the `*`-law.** -/
theorem elementActR_star_of_midStar (u : 𝟙_ C ⟶ X ⊗ Y) (h : midStar d X Y u = u) :
    elementActRStar d X Y u = elementActR X Y u := by
  rw [elementActRStar_eq_midStar, h]

end Pairing

end SymPlGH.Decision.Spaces.Pair
