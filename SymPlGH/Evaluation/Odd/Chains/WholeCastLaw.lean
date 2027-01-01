module

public import SymPlGH.Evaluation.Odd.Chains.WireLetterTurnedRight

/-!
# The module law of a whole action after a projection, and through a cast of the host (Lemma 15.17)

Lemma 15.17 (one module law of the whole host serves every block), Lemma 15.17 (the crossed
product).

For a host `H` with a product `N` (the braided-opposite product of the host) and a projection `e` absorbed by `N`:

* `whole_law_of_uncut`, `whole_law_of_uncut_right`: **an action `U` that is a module for `N` at the scale `c` gives the
  action `c • ((e ▷ P) ≫ U)` after the projection, a module for `N`**, on the left and on the right;
* `cast_law_of_crossed`, `cast_law_of_crossed_right`: **an action of `X₁ ⊗ X₂` that is a module for a product `Mx`
  gives, through an isomorphism `φ : H ≅ X₁ ⊗ X₂` carrying `N` to `a • Mx`, an action of `H` that is a module for `N`
  at the scale `a`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {H P Y : C}

/-- **The action after the projection is a module for the product** when the uncut action is a module at the scale
`c` and the product absorbs the projection on both sides. -/
theorem whole_law_of_uncut {e : H ⟶ H} {N : H ⊗ H ⟶ H} {U : H ⊗ P ⟶ P} (c : ℂ) (he : (e ⊗ₘ e) ≫ N = N)
    (hNe : N ≫ e = N) (hU : (N ▷ P) ≫ U = c • ((α_ H H P).hom ≫ (H ◁ U) ≫ U)) :
    (N ▷ P) ≫ (c • ((e ▷ P) ≫ U)) = (α_ H H P).hom ≫ (H ◁ (c • ((e ▷ P) ≫ U))) ≫ (c • ((e ▷ P) ≫ U)) := by
  have hL : (N ▷ P) ≫ (e ▷ P) ≫ U = c • (((e ⊗ₘ e) ▷ P) ≫ (α_ H H P).hom ≫ (H ◁ U) ≫ U) := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hNe, ← he, MonoidalCategory.comp_whiskerRight_assoc, hU,
      Linear.comp_smul]
  have hR : (α_ H H P).hom ≫ (H ◁ ((e ▷ P) ≫ U)) ≫ (e ▷ P) ≫ U =
      ((e ⊗ₘ e) ▷ P) ≫ (α_ H H P).hom ≫ (H ◁ U) ≫ U := by
    calc (α_ H H P).hom ≫ (H ◁ ((e ▷ P) ≫ U)) ≫ (e ▷ P) ≫ U
        = (α_ H H P).hom ≫ (H ◁ (e ▷ P)) ≫ ((H ◁ U) ≫ (e ▷ P)) ≫ U := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (α_ H H P).hom ≫ (H ◁ (e ▷ P)) ≫ ((e ▷ (H ⊗ P)) ≫ (H ◁ U)) ≫ U := by
          rw [MonoidalCategory.whisker_exchange]
      _ = _ := by
          rw [MonoidalCategory.tensorHom_def']
          monoidal
  simp only [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, smul_smul]
  rw [hL, hR, smul_smul]

/-- **The right action after the projection is a module for the product.** -/
theorem whole_law_of_uncut_right {e : H ⟶ H} {N : H ⊗ H ⟶ H} {U : P ⊗ H ⟶ P} (c : ℂ) (he : (e ⊗ₘ e) ≫ N = N)
    (hNe : N ≫ e = N) (hU : (P ◁ N) ≫ U = c • ((α_ P H H).inv ≫ (U ▷ H) ≫ U)) :
    (P ◁ N) ≫ (c • ((P ◁ e) ≫ U)) = (α_ P H H).inv ≫ ((c • ((P ◁ e) ≫ U)) ▷ H) ≫ (c • ((P ◁ e) ≫ U)) := by
  have hL : (P ◁ N) ≫ (P ◁ e) ≫ U = c • ((P ◁ (e ⊗ₘ e)) ≫ (α_ P H H).inv ≫ (U ▷ H) ≫ U) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hNe, ← he, MonoidalCategory.whiskerLeft_comp_assoc, hU,
      Linear.comp_smul]
  have hR : (α_ P H H).inv ≫ (((P ◁ e) ≫ U) ▷ H) ≫ (P ◁ e) ≫ U =
      (P ◁ (e ⊗ₘ e)) ≫ (α_ P H H).inv ≫ (U ▷ H) ≫ U := by
    calc (α_ P H H).inv ≫ (((P ◁ e) ≫ U) ▷ H) ≫ (P ◁ e) ≫ U
        = (α_ P H H).inv ≫ ((P ◁ e) ▷ H) ≫ ((U ▷ H) ≫ (P ◁ e)) ≫ U := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = (α_ P H H).inv ≫ ((P ◁ e) ▷ H) ≫ (((P ⊗ H) ◁ e) ≫ (U ▷ H)) ≫ U := by
          rw [← MonoidalCategory.whisker_exchange]
      _ = _ := by
          rw [MonoidalCategory.tensorHom_def]
          monoidal
  simp only [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight, smul_smul]
  rw [hL, hR, smul_smul]

variable {X₁ X₂ : C}

/-- **An action of `X₁ ⊗ X₂` that is a module for `Mx` is, through `φ : H ≅ X₁ ⊗ X₂` carrying `N` to `a • Mx`, a module
for `N` at the scale `a`.** -/
theorem cast_law_of_crossed (φ : H ≅ X₁ ⊗ X₂) {N : H ⊗ H ⟶ H} {Mx : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂} (a : ℂ)
    (hN : N = (φ.hom ⊗ₘ φ.hom) ≫ (a • Mx) ≫ φ.inv) {T : (X₁ ⊗ X₂) ⊗ P ⟶ P}
    (hT : (Mx ▷ P) ≫ T = (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) P).hom ≫ ((X₁ ⊗ X₂) ◁ T) ≫ T) :
    (N ▷ P) ≫ (φ.hom ▷ P) ≫ T = a • ((α_ H H P).hom ≫ (H ◁ ((φ.hom ▷ P) ≫ T)) ≫ (φ.hom ▷ P) ≫ T) := by
  have hL : (N ▷ P) ≫ (φ.hom ▷ P) ≫ T = a • (((φ.hom ⊗ₘ φ.hom) ▷ P) ≫ (Mx ▷ P) ≫ T) := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hN]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.comp_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalCategory.comp_whiskerRight]
  have hR : (α_ H H P).hom ≫ (H ◁ ((φ.hom ▷ P) ≫ T)) ≫ (φ.hom ▷ P) ≫ T =
      ((φ.hom ⊗ₘ φ.hom) ▷ P) ≫ (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) P).hom ≫ ((X₁ ⊗ X₂) ◁ T) ≫ T := by
    calc (α_ H H P).hom ≫ (H ◁ ((φ.hom ▷ P) ≫ T)) ≫ (φ.hom ▷ P) ≫ T
        = (α_ H H P).hom ≫ (H ◁ (φ.hom ▷ P)) ≫ ((H ◁ T) ≫ (φ.hom ▷ P)) ≫ T := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (α_ H H P).hom ≫ (H ◁ (φ.hom ▷ P)) ≫ ((φ.hom ▷ ((X₁ ⊗ X₂) ⊗ P)) ≫ ((X₁ ⊗ X₂) ◁ T)) ≫ T := by
          rw [MonoidalCategory.whisker_exchange]
      _ = _ := by
          rw [MonoidalCategory.tensorHom_def']
          monoidal
  rw [hL, hT, hR]

/-- **A right action of `X₁ ⊗ X₂` that is a module for `Mx` is, through `φ : H ≅ X₁ ⊗ X₂` carrying `N` to `a • Mx`, a
module for `N` at the scale `a`.** -/
theorem cast_law_of_crossed_right (φ : H ≅ X₁ ⊗ X₂) {N : H ⊗ H ⟶ H} {Mx : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂}
    (a : ℂ) (hN : N = (φ.hom ⊗ₘ φ.hom) ≫ (a • Mx) ≫ φ.inv) {T : P ⊗ (X₁ ⊗ X₂) ⟶ P}
    (hT : (P ◁ Mx) ≫ T = (α_ P (X₁ ⊗ X₂) (X₁ ⊗ X₂)).inv ≫ (T ▷ (X₁ ⊗ X₂)) ≫ T) :
    (P ◁ N) ≫ (P ◁ φ.hom) ≫ T = a • ((α_ P H H).inv ≫ (((P ◁ φ.hom) ≫ T) ▷ H) ≫ (P ◁ φ.hom) ≫ T) := by
  have hL : (P ◁ N) ≫ (P ◁ φ.hom) ≫ T = a • ((P ◁ (φ.hom ⊗ₘ φ.hom)) ≫ (P ◁ Mx) ≫ T) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hN]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonoidalCategory.whiskerLeft_comp]
  have hR : (α_ P H H).inv ≫ (((P ◁ φ.hom) ≫ T) ▷ H) ≫ (P ◁ φ.hom) ≫ T =
      (P ◁ (φ.hom ⊗ₘ φ.hom)) ≫ (α_ P (X₁ ⊗ X₂) (X₁ ⊗ X₂)).inv ≫ (T ▷ (X₁ ⊗ X₂)) ≫ T := by
    calc (α_ P H H).inv ≫ (((P ◁ φ.hom) ≫ T) ▷ H) ≫ (P ◁ φ.hom) ≫ T
        = (α_ P H H).inv ≫ ((P ◁ φ.hom) ▷ H) ≫ ((T ▷ H) ≫ (P ◁ φ.hom)) ≫ T := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = (α_ P H H).inv ≫ ((P ◁ φ.hom) ▷ H) ≫ (((P ⊗ (X₁ ⊗ X₂)) ◁ φ.hom) ≫ (T ▷ (X₁ ⊗ X₂))) ≫ T := by
          rw [← MonoidalCategory.whisker_exchange]
      _ = _ := by
          rw [MonoidalCategory.tensorHom_def]
          monoidal
  rw [hL, hT, hR]

end SymPlGH.Evaluation.Odd.Chains
