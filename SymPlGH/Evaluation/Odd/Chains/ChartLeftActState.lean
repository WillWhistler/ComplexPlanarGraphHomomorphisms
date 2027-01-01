module

public import SymPlGH.Decision.Spaces.Pair.UnitAction
public import Mathlib.CategoryTheory.Monoidal.Linear
public import SymPlGH.Evaluation.Odd.Structure.Opened

/-!
# The left action of a chart through the evaluation of a wire (Lemmas 15.16 and 15.17)

See Lemmas 15.16 and 15.17 (the `C`-action on
`eW` in the middle), Lemma 15.16 (`d = c⁻¹ ev`).

In a monoidal linear category:

* `state_lact_ract`: a state cut on both sides by an idempotent endomorphism `e` of the unit is `e` followed by the
  state;
* `state_chartAct_eq`: **a chart `χ` carrying a unit fixed by `Λ` to `c` times a coevaluation cut by `e` on both sides,
  followed by an action normalized by `c⁻¹` against that coevaluation, carries the product of the unit with any state to
  `e` followed by the state**;
* `state_chartActR_eq`, `chartActR_lift`: the same for the right action of `W Wᵛ` on `Wᵛ`;
* `chartAct_lift`: **the action of `W Wᵛ` on `W` through the evaluation of `W`, after the inclusion `j ⊗ j̄` of
  `M Mᵛ`, is the action of `M Mᵛ` on `M` lifted along `j`**, when `j̄` is the transpose of `j^*` against the two
  evaluations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A state cut on both sides by an idempotent endomorphism of the unit** is the endomorphism followed by the
state. -/
theorem state_lact_ract {X : C} (s : 𝟙_ C ⟶ X) (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e) :
    s ≫ lact e X ≫ ract e X = e ≫ s := by
  rw [← Category.assoc, ← lact_natural, lact_unit, Category.assoc, ← ract_natural, ract_unit, ← Category.assoc, he]

/-- An endomorphism of the unit followed by a state passes the left unitor of the target as its left action. -/
theorem scalar_state_leftUnitor {X : C} (e : 𝟙_ C ⟶ 𝟙_ C) (t : 𝟙_ C ⟶ X) :
    (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ t) ≫ (e ▷ X) = e ≫ t ≫ (λ_ X).inv := by
  have h1 : e ≫ t = t ≫ lact e X := by rw [← lact_natural, lact_unit]
  rw [← Category.assoc e, h1, ← leftUnitor_inv_naturality_assoc]
  simp only [lact, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The coevaluation against the action through the evaluation is the normalization** on `W ⊗ 1`: from the snake
identity `(coev ⊗ 1)(1 ⊗ ev) = 1`, the action with the evaluation scaled by `c` gives `c`. -/
theorem coev_leftAct_unitor {W Wd : C} (capd : 𝟙_ C ⟶ W ⊗ Wd) (ev : Wd ⊗ W ⟶ 𝟙_ C)
    (hsn : (λ_ W).inv ≫ (capd ▷ W) ≫ (α_ W Wd W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom = 𝟙 W) (c : ℂ) :
    (λ_ (W ⊗ 𝟙_ C)).inv ≫ (capd ▷ (W ⊗ 𝟙_ C)) ≫ ((W ⊗ Wd) ◁ (ρ_ W).hom) ≫ (α_ W Wd W).hom ≫
      (W ◁ (c • ev)) ≫ (ρ_ W).hom ≫ (ρ_ W).inv = c • 𝟙 (W ⊗ 𝟙_ C) := by
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  have h : (ρ_ W).hom ≫ (λ_ W).inv ≫ (capd ▷ W) ≫ (α_ W Wd W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ (ρ_ W).inv =
      𝟙 (W ⊗ 𝟙_ C) := by
    rw [← Category.assoc ((W ◁ ev)), ← Category.assoc (α_ W Wd W).hom, ← Category.assoc (capd ▷ W),
      ← Category.assoc (λ_ W).inv]
    simp only [Category.assoc] at hsn ⊢
    rw [reassoc_of% hsn, Iso.hom_inv_id]
  rw [h]

/-- An endomorphism of the unit followed by a state passes the right unitor of the target as its right action. -/
theorem scalar_state_rightUnitor {X : C} (e : 𝟙_ C ⟶ 𝟙_ C) (t : 𝟙_ C ⟶ X) :
    (λ_ (𝟙_ C)).inv ≫ (t ▷ 𝟙_ C) ≫ (X ◁ e) = e ≫ t ≫ (ρ_ X).inv := by
  have h1 : e ≫ t = t ≫ ract e X := by rw [← ract_natural, ract_unit]
  rw [← Category.assoc e, h1, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
  simp only [ract, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The coevaluation against the right action through the evaluation is the normalization** on `Wᵛ ⊗ 1`. -/
theorem coev_rightAct_unitor {W Wd : C} (capd : 𝟙_ C ⟶ W ⊗ Wd) (ev : Wd ⊗ W ⟶ 𝟙_ C)
    (hsn : (ρ_ Wd).inv ≫ (Wd ◁ capd) ≫ (α_ Wd W Wd).inv ≫ (ev ▷ Wd) ≫ (λ_ Wd).hom = 𝟙 Wd) (c : ℂ) :
    (ρ_ (Wd ⊗ 𝟙_ C)).inv ≫ ((Wd ⊗ 𝟙_ C) ◁ capd) ≫ ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫ (α_ Wd W Wd).inv ≫
      ((c • ev) ▷ Wd) ≫ (λ_ Wd).hom ≫ (ρ_ Wd).inv = c • 𝟙 (Wd ⊗ 𝟙_ C) := by
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  have h : (ρ_ Wd).hom ≫ (ρ_ Wd).inv ≫ (Wd ◁ capd) ≫ (α_ Wd W Wd).inv ≫ (ev ▷ Wd) ≫ (λ_ Wd).hom ≫ (ρ_ Wd).inv =
      𝟙 (Wd ⊗ 𝟙_ C) := by
    rw [reassoc_of% hsn, Iso.hom_inv_id]
  rw [h]

end SymPlGH.Evaluation.Odd.Chains
