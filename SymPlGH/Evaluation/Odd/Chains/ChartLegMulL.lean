module

public import SymPlGH.Evaluation.Odd.Chains.ChartLegMul

/-!
# The module law of the left leg of a multiplicative chart (Lemma 15.17)

Lemma 15.17 (the left leg acts by the left action on `S`), (Lemma 15.16).

For `ev : Wᵛ W → 1`, the product `m = 1_W ⊗ ev ⊗ 1_(Wᵛ)` of `W Wᵛ` and a chart `χ : H → W Wᵛ` carrying a product `μ`
of `H` to `m`, the left leg `l = (χ ▷ W) α (W ◁ ev) ρ e` cut by a map `e` which it absorbs on its input satisfies the
left module law `(μ ▷ W) l = α (H ◁ l) l` (`legL_mul_of_chart`): the left action `α (W ◁ ev) ρ` of `W Wᵛ` on `W` is an
action for `m` (`leftActEv_mul`). The leg absorbs on its input the left action of a closed arrow whose right action
fixes the chart (`legL_lact_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H W Wv : C}

/-- **The left action of `W Wᵛ` on `W` by the evaluation is an action for the product contracting `Wᵛ W`.** -/
theorem leftActEv_mul (ev : Wv ⊗ W ⟶ 𝟙_ C) :
    (((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom)) ▷ W) ≫
        ((α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom) =
      (α_ (W ⊗ Wv) (W ⊗ Wv) W).hom ≫ ((W ⊗ Wv) ◁ ((α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom)) ≫
        ((α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom) := by
  have ex : ((Wv ⊗ W) ◁ ev) ≫ (ev ▷ 𝟙_ C) = (ev ▷ (Wv ⊗ W)) ≫ (𝟙_ C ◁ ev) :=
    MonoidalCategory.whisker_exchange ev ev
  calc _ = 𝟙 _ ⊗≫ (W ◁ ((ev ▷ (Wv ⊗ W)) ≫ (𝟙_ C ◁ ev))) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← ex]
        monoidal

/-- **The left module law of the leg of a multiplicative chart** (Lemma 15.17): for `χ` carrying `μ` to the product
`m` of `W Wᵛ` and a cut `e` absorbed by the leg on its input, `(μ ▷ W) l = α (H ◁ l) l`. -/
theorem legL_mul_of_chart (χ : H ⟶ W ⊗ Wv) (ev : Wv ⊗ W ⟶ 𝟙_ C) (e : W ⟶ W) (μ : H ⊗ H ⟶ H)
    (hχ : (χ ⊗ₘ χ) ≫ (α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom) =
      μ ≫ χ)
    (he : (H ◁ e) ≫ ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e) =
      (χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e) :
    (μ ▷ W) ≫ ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e) =
      (α_ H H W).hom ≫ (H ◁ ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e)) ≫
        ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e) := by
  set f : (W ⊗ Wv) ⊗ W ⟶ W := (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom with hf
  set m : (W ⊗ Wv) ⊗ (W ⊗ Wv) ⟶ W ⊗ Wv :=
    (α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom) with hm
  have hla : (m ▷ W) ≫ f = (α_ (W ⊗ Wv) (W ⊗ Wv) W).hom ≫ ((W ⊗ Wv) ◁ f) ≫ f := by
    rw [hf, hm, leftActEv_mul ev]
  have hL : (χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e = (χ ▷ W) ≫ f ≫ e := by
    simp only [hf, Category.assoc]
  have hstr : (α_ H H W).hom ≫ (H ◁ (χ ▷ W)) ≫ ((χ ▷ ((W ⊗ Wv) ⊗ W))) =
      ((χ ⊗ₘ χ) ▷ W) ≫ (α_ (W ⊗ Wv) (W ⊗ Wv) W).hom := by
    rw [MonoidalCategory.tensorHom_def']
    monoidal
  rw [hL]
  calc (μ ▷ W) ≫ ((χ ▷ W) ≫ f ≫ e)
      = (((χ ⊗ₘ χ) ≫ m) ▷ W) ≫ f ≫ e := by
        have h1 : (μ ▷ W) ≫ (χ ▷ W) = ((χ ⊗ₘ χ) ≫ m) ▷ W := by
          rw [← MonoidalCategory.comp_whiskerRight, hχ]
        rw [← Category.assoc, h1]
    _ = ((χ ⊗ₘ χ) ▷ W) ≫ ((m ▷ W) ≫ f) ≫ e := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (((χ ⊗ₘ χ) ▷ W) ≫ (α_ (W ⊗ Wv) (W ⊗ Wv) W).hom) ≫ ((W ⊗ Wv) ◁ f) ≫ f ≫ e := by
        rw [hla]
        simp only [Category.assoc]
    _ = (α_ H H W).hom ≫ (H ◁ (χ ▷ W)) ≫ ((χ ▷ ((W ⊗ Wv) ⊗ W)) ≫ ((W ⊗ Wv) ◁ f)) ≫ f ≫ e := by
        rw [← hstr]
        simp only [Category.assoc]
    _ = (α_ H H W).hom ≫ (H ◁ ((χ ▷ W) ≫ f)) ≫ ((χ ▷ W) ≫ f ≫ e) := by
        rw [← MonoidalCategory.whisker_exchange]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ H H W).hom ≫ (H ◁ ((χ ▷ W) ≫ f)) ≫ ((H ◁ e) ≫ ((χ ▷ W) ≫ f ≫ e)) := by
        rw [← hL, he]
    _ = (α_ H H W).hom ≫ (H ◁ ((χ ▷ W) ≫ f ≫ e)) ≫ ((χ ▷ W) ≫ f ≫ e) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The left leg absorbs the left action of a closed arrow on its input** when the chart is fixed by its right
action on `W Wᵛ`: the closed arrow passes the evaluation `Wᵛ W`. -/
theorem legL_lact_absorb (χ : H ⟶ W ⊗ Wv) (ev : Wv ⊗ W ⟶ 𝟙_ C) (e : W ⟶ W) (z : 𝟙_ C ⟶ 𝟙_ C)
    (hχ : χ ≫ (ρ_ (W ⊗ Wv)).inv ≫ ((W ⊗ Wv) ◁ z) ≫ (ρ_ (W ⊗ Wv)).hom = χ) (e' : W ⟶ W)
    (he' : e' = (λ_ W).inv ≫ (z ▷ W) ≫ (λ_ W).hom) :
    (H ◁ e') ≫ ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e) =
      (χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e := by
  subst he'
  have hz : (W ⊗ Wv) ◁ ((λ_ W).inv ≫ (z ▷ W) ≫ (λ_ W).hom) =
      ((ρ_ (W ⊗ Wv)).inv ≫ ((W ⊗ Wv) ◁ z) ≫ (ρ_ (W ⊗ Wv)).hom) ▷ W := by monoidal
  calc (H ◁ ((λ_ W).inv ≫ (z ▷ W) ≫ (λ_ W).hom)) ≫
        ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e)
      = ((H ◁ ((λ_ W).inv ≫ (z ▷ W) ≫ (λ_ W).hom)) ≫ (χ ▷ W)) ≫
          (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e := by simp only [Category.assoc]
    _ = ((χ ▷ W) ≫ ((W ⊗ Wv) ◁ ((λ_ W).inv ≫ (z ▷ W) ≫ (λ_ W).hom))) ≫
          (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e := by rw [MonoidalCategory.whisker_exchange]
    _ = (χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e := by
        rw [hz, ← MonoidalCategory.comp_whiskerRight, hχ]

end SymPlGH.Evaluation.Odd.Chains
