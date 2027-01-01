module

public import SymPlGH.Evaluation.Odd.Chains.PositionSeed

/-!
# Positions commuting with a corner (in the proof of Lemma 15.16)

See the proof of Lemma 15.16 (`l := z^L_i` commutes with `N`, by Theorem 15.11, and acts
centrally on `calA`, so it commutes with `pP = Pp = P_p`). An endomorphism of the unit that commutes
with an object commutes with every retract of it split by an isometry (`unitCommutes_of_split`);
in particular with the corner `p calA` of `positionSplit` (`positionSplit_unitCommutes`), which is
the field `own_D` of the shore data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A commuting endomorphism of the unit commutes with a split retract.** -/
theorem unitCommutes_of_split {E Z : C} (j : E ⟶ Z) (iso : j ≫ d.adjoint j = 𝟙 E)
    {l : 𝟙_ C ⟶ 𝟙_ C} (hl : UnitCommutes l Z) : UnitCommutes l E := by
  change unitLeft l E = unitRight l E
  calc unitLeft l E = unitLeft l E ≫ j ≫ d.adjoint j := by rw [iso, Category.comp_id]
    _ = j ≫ unitLeft l Z ≫ d.adjoint j := by rw [← Category.assoc, unitLeft_natural, Category.assoc]
    _ = j ≫ unitRight l Z ≫ d.adjoint j := by rw [unitLeft_eq_unitRight hl]
    _ = unitRight l E ≫ j ≫ d.adjoint j := by rw [← Category.assoc j, ← unitRight_natural,
          Category.assoc]
    _ = unitRight l E := by rw [iso, Category.comp_id]

/-- **The own positions commute with the corner `p calA`** (in the proof of Lemma 15.16). -/
theorem positionSplit_unitCommutes (Z : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hp : UnitCommutes p Z.obj) {E : C} (j : E ⟶ Z.obj) (iso : j ≫ d.adjoint j = 𝟙 E)
    (range : d.adjoint j ≫ j = unitLeft p Z.obj) {l : 𝟙_ C ⟶ 𝟙_ C} (hl : UnitCommutes l Z.obj) :
    UnitCommutes l (positionSplit Z p hp j iso range).retract.alg.obj :=
  unitCommutes_of_split (d := d) j iso hl

end SymPlGH.Evaluation.Odd.Chains
