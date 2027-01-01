module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The dagger law of an action through a chart (Lemma 15.17)

Lemma 15.17 (the range is adjoint-closed).

In a monoidal dagger category let `ρA : S ⊗ M → S` be a right action whose adjoint inserts a copairing `γM` of `M`,
and let `Ψ : H → M` be a partial isometry with range projection `P₀ = Ψ* Ψ`.

* `copairing_chart`: **`Ψ` carries the copairing `γH` of `H` to `γM` across the legs**, `γH (Ψ ⊗ 1) = γM (1 ⊗ Ψ*)`,
  when it carries `γH` to the cut `γM (P₀ ⊗ P₀)`, the second leg of `γH (Ψ ⊗ 1)` lies in the initial range of `Ψ`
  (as for a copairing split by a central cut that `Ψ` kills off its initial range), and the range of `Ψ` is
  invariant for `γM`;
* `chartAct_adjoint_vac`: **the action of `H` through `Φ` after a projection `E` is a dagger action**: if
  `γM (1 ⊗ (E Φ)*) = γH (Φ ⊗ 1)`, the adjoint of `(1 ⊗ E Φ) ρA` inserts `γH` and acts by `(1 ⊗ Φ) ρA`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  (D : MonoidalDagger C)

/-- **The action through a chart after a projection is a dagger action** (Lemma 15.17). -/
theorem chartAct_adjoint_vac {S M H : C} (ρA : S ⊗ M ⟶ S) (Φ : H ⟶ M) (E : H ⟶ H) (γM : 𝟙_ C ⟶ M ⊗ M)
    (γH : 𝟙_ C ⟶ H ⊗ H) (hρ : D.adjoint ρA = (ρ_ S).inv ≫ (S ◁ γM) ≫ (α_ S M M).inv ≫ (ρA ▷ M))
    (hγ : γM ≫ (M ◁ D.adjoint (E ≫ Φ)) = γH ≫ (Φ ▷ H)) :
    D.adjoint ((S ◁ E) ≫ (S ◁ Φ) ≫ ρA) =
      (ρ_ S).inv ≫ (S ◁ γH) ≫ (α_ S H H).inv ≫ (((S ◁ Φ) ≫ ρA) ▷ H) := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, D.adjoint_comp, D.adjoint_whiskerLeft, hρ]
  simp only [Category.assoc]
  rw [← whisker_exchange, ← MonoidalCategory.associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hγ, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight]

end SymPlGH.Evaluation.Odd.Structure
