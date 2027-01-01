module

public import SymPlGH.Decision.Spaces.Pair.ChartCupInvariant
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Two-sided cuts by an endomorphism of the unit are invariant for every cup (Section 15)

Section 15 (`C := S Sᵛ = e W Wᵛ e`, the pad as the two-sided cut of the wire algebra),
Lemma 15.17.

For an idempotent endomorphism `z` of the unit, the two-sided cut `lact z A ≫ ract z A` of an object `A` is invariant
for **every** map `c : 𝟙 → A ⊗ A` (`cupInvariant_lact_ract`): the left action of `z` on the first factor and its right
action on the second factor act on `c` through the unit, and between the two factors the right action on the first
is the left action on the second. In particular the range of the inclusion of the cut pair `S Sᵛ → W Wᵛ` is
invariant for the cup of `W.dualEnd s`, and so is every two-sided cut of a wire algebra by a central projection.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The two-sided cut by an idempotent endomorphism of the unit is invariant for every cup**:
`c (1 ⊗ z·z) = c (z·z ⊗ z·z)` for `c : 𝟙 → A ⊗ A`, where `z·z := lact z A ≫ ract z A`. -/
theorem cupInvariant_lact_ract [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {z : 𝟙_ C ⟶ 𝟙_ C} (hz : z ≫ z = z) {A : C} (c : 𝟙_ C ⟶ A ⊗ A) :
    CupInvariant c (lact z A ≫ ract z A) := by
  unfold CupInvariant
  have hL : c ≫ (lact z A ▷ A) = z ≫ c := by rw [← lact_tensor, ← lact_natural, lact_unit]
  have hR : c ≫ (A ◁ ract z A) = z ≫ c := by rw [← ract_tensor, ← ract_natural, ract_unit]
  have hM : ract z A ▷ A = A ◁ lact z A := (whiskerLeft_lact z A A).symm
  have hLi : lact z A ≫ lact z A = lact z A := by rw [lact_comp, hz]
  have hLR : (A ◁ lact z A) ≫ (A ◁ ract z A) = (A ◁ ract z A) ≫ (A ◁ lact z A) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, lact_ract]
  -- both sides reduce to `z ≫ c ≫ (A ◁ lact z A)`
  have key : c ≫ (A ◁ lact z A) ≫ (A ◁ ract z A) = z ≫ c ≫ (A ◁ lact z A) := by
    rw [hLR, ← Category.assoc, hR, Category.assoc]
  calc c ≫ (A ◁ (lact z A ≫ ract z A)) = z ≫ c ≫ (A ◁ lact z A) := by
        rw [MonoidalCategory.whiskerLeft_comp, key]
    _ = z ≫ z ≫ c ≫ (A ◁ lact z A) := by rw [← Category.assoc z z, hz]
    _ = z ≫ c ≫ (A ◁ lact z A) ≫ (A ◁ lact z A) ≫ (A ◁ ract z A) := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hLi, key]
    _ = c ≫ (lact z A ▷ A) ≫ (ract z A ▷ A) ≫ (A ◁ lact z A) ≫ (A ◁ ract z A) := by
        rw [hM, ← Category.assoc c (lact z A ▷ A), hL]; simp only [Category.assoc]
    _ = c ≫ ((lact z A ≫ ract z A) ⊗ₘ (lact z A ≫ ract z A)) := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]

end SymPlGH.Decision.Spaces.Pair
