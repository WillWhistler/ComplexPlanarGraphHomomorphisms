module

public import SymPlGH.Decision.Spaces.Pair.ChartRangeStar

/-!
# Projections invariant for a cup, and their transport along charts (Lemma 15.17)

Section 15 (the range is adjoint-closed; the counit lives in grade zero:
the copairing is invariant for the grade projection).

A projection `P` on `A` is **invariant for a cup** `c : 𝟙 → A ⊗ A` when `c (1 ⊗ P) = c (P ⊗ P)` (`CupInvariant`): the
cup restricted on its second leg to the range of `P` lies in the range of `P ⊗ P`. For the Frobenius cup `η m^*` of a
middle pair this is the premise `hcup` of `elementActR_star_of_chartRange`.

* `cupInvariant_comp`: commuting invariant projections have an invariant product;
* `cupInvariant_conj_iso`: **an isometry `φ : A → B` carrying the cup of `B` to that of `A` and whose range is
  invariant carries invariant projections of `A` to invariant projections of `B`**, `P ↦ φ^* P φ`;
* `cupInvariant_conj_coiso`: **a map `φ : A → B` carrying the cup of `A` to that of `B`** carries an invariant
  projection commuting with the initial projection `φ φ^*` (itself invariant) to an invariant projection of `B`.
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

/-- **A projection invariant for a cup**: `c (1 ⊗ P) = c (P ⊗ P)`. -/
def CupInvariant {A : C} (c : 𝟙_ C ⟶ A ⊗ A) (P : A ⟶ A) : Prop :=
  c ≫ (A ◁ P) = c ≫ (P ⊗ₘ P)

/-- **Commuting invariant projections have an invariant product.** -/
theorem cupInvariant_comp {A : C} {c : 𝟙_ C ⟶ A ⊗ A} {P E : A ⟶ A} (hP : CupInvariant c P)
    (hE : CupInvariant c E) (hPE : P ≫ E = E ≫ P) : CupInvariant c (E ≫ P) := by
  unfold CupInvariant at *
  calc c ≫ (A ◁ (E ≫ P)) = (c ≫ (A ◁ E)) ≫ (A ◁ P) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = c ≫ (E ▷ A) ≫ (A ◁ (P ≫ E)) := by
        rw [hE, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp, ← hPE]
    _ = (c ≫ (A ◁ P)) ≫ (E ⊗ₘ E) := by
        rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
    _ = c ≫ ((E ≫ P) ⊗ₘ (E ≫ P)) := by
        rw [hP, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hPE]

/-- **Transport of invariant projections along an isometry carrying the cups** (Lemma 15.17): for `φ : A → B` with
`φ φ^* = 1`, `c_B (φ^* ⊗ φ^*) = c_A` and the range `φ^* φ` invariant, `φ^* P φ` is invariant for `c_B` when `P` is
invariant for `c_A`. -/
theorem cupInvariant_conj_iso (d : MonoidalDagger C) {A B : C} {cA : 𝟙_ C ⟶ A ⊗ A} {cB : 𝟙_ C ⟶ B ⊗ B}
    {φ : A ⟶ B} {P : A ⟶ A} (hφ : φ ≫ d.adjoint φ = 𝟙 A) (hc : cB ≫ (d.adjoint φ ⊗ₘ d.adjoint φ) = cA)
    (hR : CupInvariant cB (d.adjoint φ ≫ φ)) (hP : CupInvariant cA P) :
    CupInvariant cB (d.adjoint φ ≫ P ≫ φ) := by
  unfold CupInvariant at *
  have k0 : d.adjoint φ ≫ φ ≫ d.adjoint φ = d.adjoint φ := by rw [hφ, Category.comp_id]
  have k1 : cB ≫ (B ◁ d.adjoint φ) = cA ≫ (φ ▷ A) := by
    calc cB ≫ (B ◁ d.adjoint φ) = (cB ≫ (B ◁ (d.adjoint φ ≫ φ))) ≫ (B ◁ d.adjoint φ) := by
          rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, k0]
      _ = cA ≫ (φ ▷ A) := by
          rw [hR, ← hc, ← MonoidalCategory.tensorHom_comp_tensorHom]
          simp only [Category.assoc]
          rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hφ,
            MonoidalCategory.tensorHom_id]
  calc cB ≫ (B ◁ (d.adjoint φ ≫ P ≫ φ)) = (cB ≫ (B ◁ d.adjoint φ)) ≫ (B ◁ P) ≫ (B ◁ φ) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (cA ≫ (A ◁ P)) ≫ (φ ⊗ₘ φ) := by
        rw [k1, Category.assoc, ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
    _ = cB ≫ ((d.adjoint φ ≫ P ≫ φ) ⊗ₘ (d.adjoint φ ≫ P ≫ φ)) := by
        rw [hP, ← hc]
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- **Transport of invariant projections along a map carrying the cups**: for `φ : A → B` with `c_A (φ ⊗ φ) = c_B`,
a projection `P` invariant for `c_A` and commuting with the invariant projection `φ φ^*` gives the invariant
projection `φ^* P φ` of `B` (for a coisometry `φ`, the chart of a host onto a whole algebra). -/
theorem cupInvariant_conj_coiso (d : MonoidalDagger C) {A B : C} {cA : 𝟙_ C ⟶ A ⊗ A} {cB : 𝟙_ C ⟶ B ⊗ B}
    {φ : A ⟶ B} {P : A ⟶ A} (hc : cA ≫ (φ ⊗ₘ φ) = cB)
    (hE : CupInvariant cA (φ ≫ d.adjoint φ)) (hP : CupInvariant cA P)
    (hPE : P ≫ (φ ≫ d.adjoint φ) = (φ ≫ d.adjoint φ) ≫ P) :
    CupInvariant cB (d.adjoint φ ≫ P ≫ φ) := by
  have hQ := cupInvariant_comp hP hE hPE
  unfold CupInvariant at *
  have t : ∀ g : A ⟶ A, (φ ⊗ₘ φ) ≫ (B ◁ (d.adjoint φ ≫ g ≫ φ)) = (A ◁ (φ ≫ d.adjoint φ ≫ g)) ≫ (φ ⊗ₘ φ) := by
    intro g
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    simp only [Category.assoc]
  calc cB ≫ (B ◁ (d.adjoint φ ≫ P ≫ φ)) = (cA ≫ (A ◁ ((φ ≫ d.adjoint φ) ≫ P))) ≫ (φ ⊗ₘ φ) := by
        rw [← hc, Category.assoc, t]; simp only [Category.assoc]
    _ = cA ≫ (((φ ≫ d.adjoint φ) ≫ P) ⊗ₘ ((φ ≫ d.adjoint φ) ≫ P)) ≫ (φ ⊗ₘ φ) := by
        rw [hQ, Category.assoc]
    _ = cB ≫ ((d.adjoint φ ≫ P ≫ φ) ⊗ₘ (d.adjoint φ ≫ P ≫ φ)) := by
        rw [← hc]
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

end SymPlGH.Decision.Spaces.Pair
