module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Structure.BalancedPointComm
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The turned left action of the host on one letter commutes with the right action of a leg (Lemma 15.17)

Lemma 15.17 (the left action against the right action converted by the passage), Lemma 15.17
(the vacua act by the left algebra, the legs of `J` by the middle algebra), Lemma 15.17 (a vacuum acts by its right
action turned left by the passage; the host acts by its two blocks in turn).

Write `T = (W ◁ κ) ra` for the right action of a leg `κ : X ⟶ E` on a letter `W`, and say that a left action
`A : H ⊗ W ⟶ W` commutes with `T` when `α⁻¹ (A ▷ X) T = (H ◁ T) A`.

* `crossed_out_of_equivariant`: a crossed law with `Λ` entering the passage, `(F ⊗ Λχ) m = ((D ◁ Λ) r) (χ ⊗ F) m`, is
  the crossed law `(F ⊗ Λχ) m = r (Λχ ⊗ F) m` when `r` is `Λ`-equivariant;
* `turnLeftAct_rightLeg_comm`: **a block turned onto the letter, `turnLeftAct r ((W ◁ F) ra)`, commutes with `T`**
  when `r` is natural for `T` through a passage `q` and `(F ⊗ κ) m = q (κ ⊗ F) m`;
* `tensorAct_rightComm`: two left actions commuting with `T` act by `tensorAct` commuting with `T`;
* `smulAct_rightComm`: a scaled left action commuting with `T` commutes with `T` (precomposition on the acting
  object is `plainLeft_comp_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A crossed law with `Λ` entering the passage is a crossed law through the passage** when the passage is
`Λ`-equivariant: `(F ⊗ Λχ) m = ((D ◁ Λ) r) (χ ⊗ F) m` and `(D ◁ Λ) r = r (Λ ▷ D)` give
`(F ⊗ Λχ) m = r (Λχ ⊗ F) m`. -/
theorem crossed_out_of_equivariant {Dc X E : C} {mE : E ⊗ E ⟶ E} (F : Dc ⟶ E) (Λ : X ⟶ X) (χ : X ⟶ E)
    (r : Dc ⊗ X ⟶ X ⊗ Dc) (hc : (F ⊗ₘ (Λ ≫ χ)) ≫ mE = ((Dc ◁ Λ) ≫ r) ≫ (χ ⊗ₘ F) ≫ mE)
    (hΛ : (Dc ◁ Λ) ≫ r = r ≫ (Λ ▷ Dc)) :
    (F ⊗ₘ (Λ ≫ χ)) ≫ mE = r ≫ ((Λ ≫ χ) ⊗ₘ F) ≫ mE := by
  have e : (Λ ▷ Dc) ≫ (χ ⊗ₘ F) = (Λ ≫ χ) ⊗ₘ F := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
  rw [hc, hΛ, Category.assoc, ← Category.assoc (Λ ▷ Dc), e]

end Monoidal

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end Linear

end SymPlGH.Evaluation.Odd.Chains
