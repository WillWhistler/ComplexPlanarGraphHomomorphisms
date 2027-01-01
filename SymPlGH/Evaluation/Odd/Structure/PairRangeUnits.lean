module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoops
public import SymPlGH.Evaluation.Odd.Structure.CentreRange

/-!
# The loop projection fixes the unit, and the total-zero projection fixes the pair of units (Lemma 15.17)

Lemma 15.17 (the projection `Λ` on `C`, which the unit equalizes; every pair `(i, j)` occurs, through the
grade-zero pair of units, and the grade condition is the total-zero projection).

* `BlockBimodule.unit_loopProj`: **a state of a bimodule passing the vacuum literally, on which the two actions of the
  vacuum agree, is fixed by the loop projection** (the unit equalizes; `comp_loopProj_eq_iff`);
* `VacuumPassage.unit_regular_loopProj`, `smul_unit_regular_loopProj`: the unit of a vacuum passage, and every state
  of which it is a nonzero multiple, is fixed by the loop projection of the regular bimodule;
* `unitPair_totalZero`: **a state of grade zero for a family of grade projections gives a pair fixed by the
  total-zero projection** `Σ_g Π_g ⊗ Π_(τ g)`, for an involution `τ` fixing the grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace BlockBimodule

variable {D : MonoidalDagger C} {V : VacuumPassage D} (X : BlockBimodule V)

/-- **The unit equalizes** (Lemma 15.17): a state of the bimodule passing the vacuum literally, on which the left and
the right actions of the vacuum agree, is fixed by the loop projection. -/
theorem unit_loopProj (w : 𝟙_ C ⟶ X.obj)
    (hpass : (V.obj ◁ w) ≫ X.pass.map = (ρ_ V.obj).hom ≫ (λ_ V.obj).inv ≫ (w ▷ V.obj))
    (hlr : (V.obj ◁ w) ≫ X.left = (ρ_ V.obj).hom ≫ (λ_ V.obj).inv ≫ (w ▷ V.obj) ≫ X.right) :
    w ≫ X.loopProj = w := by
  rw [X.comp_loopProj_eq_iff]
  unfold cross
  rw [hlr, reassoc_of% hpass]

end BlockBimodule

namespace VacuumPassage

variable {D : MonoidalDagger C} (V : VacuumPassage D)

/-- **The unit of a vacuum passage is fixed by the loop projection of its regular bimodule** (Lemma 15.17). -/
alias unit_regular_loopProj := SymPlGH.Evaluation.Odd.Structure.VacuumPassage.unit_loopProj

/-- **A state whose nonzero multiple is the unit is fixed by the loop projection of the regular bimodule.** -/
theorem smul_unit_regular_loopProj {w : 𝟙_ C ⟶ V.obj} {k : ℂ} (hk : k ≠ 0) (h : V.unit = k • w) :
    w ≫ V.regular.loopProj = w := by
  have e := V.unit_regular_loopProj
  rw [h, Linear.smul_comp] at e
  exact smul_right_injective _ hk e

end VacuumPassage

variable {U : C} {G : Type} [Fintype G] [DecidableEq G]

/-- **The pair of units of grade zero is fixed by the total-zero projection** (Lemma 15.17). -/
theorem unitPair_totalZero (Pg : G → (U ⟶ U)) (τ : G → G) (g₀ : G) (hτ : τ g₀ = g₀) (w : 𝟙_ C ⟶ U)
    (hw : ∀ g, w ≫ Pg g = if g = g₀ then w else 0) :
    (w ⊗ₘ w) ≫ (∑ g, Pg g ⊗ₘ Pg (τ g)) = w ⊗ₘ w := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single g₀]
  · rw [tensorHom_comp_tensorHom, hw, hτ, hw]
    simp only [ite_true]
  · intro g _ hg
    rw [tensorHom_comp_tensorHom, hw]
    simp only [hg, ite_false]
    rw [MonoidalCategory.tensorHom_def,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ g₀) h

end SymPlGH.Evaluation.Odd.Structure
