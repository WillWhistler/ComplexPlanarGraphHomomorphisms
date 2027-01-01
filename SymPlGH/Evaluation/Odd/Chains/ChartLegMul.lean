module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# The module law of the right leg of a multiplicative chart (Lemma 15.17)

Lemma 15.17 (the right leg acts by the right action on `Sᵛ`), Lemma 15.16
(the product of `C := S Sᵛ` contracting the adjacent `Sᵛ S`).

For words `W`, `Wᵛ` with an evaluation `ev : Wᵛ W → 1`, the product `m = 1_W ⊗ ev ⊗ 1_(Wᵛ)` of `W Wᵛ` and a chart
`χ : H → W Wᵛ` carrying a product `μ` of `H` to `m`, the right leg `r = (Wᵛ ◁ χ) α⁻¹ (ev ▷ Wᵛ) λ e` cut by a map `e`
which it absorbs on its input satisfies the right module law `(r ▷ H) r = α (Wᵛ ◁ μ) r` (`legR_mul_of_chart`): the
right action `α⁻¹ (ev ▷ Wᵛ) λ` of `W Wᵛ` on `Wᵛ` is an action for `m` (`rightActEv_mul`). The leg absorbs on its
input the right action of a closed arrow whose left action fixes the chart (`legR_ract_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H W Wv : C}

/-- **The right action of `W Wᵛ` on `Wᵛ` by the evaluation is an action for the product contracting `Wᵛ W`.** -/
theorem rightActEv_mul (ev : Wv ⊗ W ⟶ 𝟙_ C) :
    (Wv ◁ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom))) ≫
        ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) =
      (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫ (((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ▷ (W ⊗ Wv)) ≫
        ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) := by
  have ex : ((Wv ⊗ W) ◁ ev) ≫ (ev ▷ 𝟙_ C) = (ev ▷ (Wv ⊗ W)) ≫ (𝟙_ C ◁ ev) :=
    MonoidalCategory.whisker_exchange ev ev
  calc _ = 𝟙 _ ⊗≫ ((((Wv ⊗ W) ◁ ev) ≫ (ev ▷ 𝟙_ C)) ▷ Wv) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [ex]
        monoidal

/-- **The right module law of the leg of a multiplicative chart** (Lemma 15.17): for `χ` carrying `μ` to the product
`m` of `W Wᵛ` and a cut `e` absorbed by the leg on its input, `(r ▷ H) r = α (Wᵛ ◁ μ) r`. -/
theorem legR_mul_of_chart (χ : H ⟶ W ⊗ Wv) (ev : Wv ⊗ W ⟶ 𝟙_ C) (e : Wv ⟶ Wv) (μ : H ⊗ H ⟶ H)
    (hχ : (χ ⊗ₘ χ) ≫ (α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom) =
      μ ≫ χ)
    (he : (e ▷ H) ≫ ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) =
      (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) :
    (((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) ▷ H) ≫
        ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) =
      (α_ Wv H H).hom ≫ (Wv ◁ μ) ≫ ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) := by
  set f : Wv ⊗ (W ⊗ Wv) ⟶ Wv := (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom with hf
  set m : (W ⊗ Wv) ⊗ (W ⊗ Wv) ⟶ W ⊗ Wv :=
    (α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom) with hm
  have hra : (f ▷ (W ⊗ Wv)) ≫ f = (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).hom ≫ (Wv ◁ m) ≫ f := by
    rw [hf, hm, rightActEv_mul ev, Iso.hom_inv_id_assoc]
  have hL : (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e = (Wv ◁ χ) ≫ f ≫ e := by
    simp only [hf, Category.assoc]
  have hstr : ((Wv ◁ χ) ▷ H) ≫ ((Wv ⊗ (W ⊗ Wv)) ◁ χ) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).hom =
      (α_ Wv H H).hom ≫ (Wv ◁ (χ ⊗ₘ χ)) := by
    rw [MonoidalCategory.tensorHom_def]
    monoidal
  rw [hL]
  calc (((Wv ◁ χ) ≫ f ≫ e) ▷ H) ≫ ((Wv ◁ χ) ≫ f ≫ e)
      = (((Wv ◁ χ) ≫ f) ▷ H) ≫ ((e ▷ H) ≫ ((Wv ◁ χ) ≫ f ≫ e)) := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (((Wv ◁ χ) ≫ f) ▷ H) ≫ ((Wv ◁ χ) ≫ f ≫ e) := by rw [← hL, he]
    _ = ((Wv ◁ χ) ▷ H) ≫ ((f ▷ H) ≫ (Wv ◁ χ)) ≫ f ≫ e := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ((Wv ◁ χ) ▷ H) ≫ ((Wv ⊗ (W ⊗ Wv)) ◁ χ) ≫ ((f ▷ (W ⊗ Wv)) ≫ f) ≫ e := by
        rw [← MonoidalCategory.whisker_exchange]
        simp only [Category.assoc]
    _ = (((Wv ◁ χ) ▷ H) ≫ ((Wv ⊗ (W ⊗ Wv)) ◁ χ) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).hom) ≫ (Wv ◁ m) ≫ f ≫ e := by
        rw [hra]
        simp only [Category.assoc]
    _ = (α_ Wv H H).hom ≫ (Wv ◁ ((χ ⊗ₘ χ) ≫ m)) ≫ f ≫ e := by
        rw [hstr]
        simp only [hm, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ Wv H H).hom ≫ (Wv ◁ μ) ≫ ((Wv ◁ χ) ≫ f ≫ e) := by
        rw [hm, hχ, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]

/-- **The right leg absorbs the right action of a closed arrow on its input** when the chart is fixed by its left
action on `W Wᵛ`: the closed arrow passes the evaluation `Wᵛ W`. -/
theorem legR_ract_absorb (χ : H ⟶ W ⊗ Wv) (ev : Wv ⊗ W ⟶ 𝟙_ C) (e : Wv ⟶ Wv) (z : 𝟙_ C ⟶ 𝟙_ C)
    (hχ : χ ≫ (λ_ (W ⊗ Wv)).inv ≫ (z ▷ (W ⊗ Wv)) ≫ (λ_ (W ⊗ Wv)).hom = χ) (e' : Wv ⟶ Wv)
    (he' : e' = (ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom) :
    (e' ▷ H) ≫ ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) =
      (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e := by
  subst he'
  have hz : ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom) ▷ (W ⊗ Wv) =
      Wv ◁ ((λ_ (W ⊗ Wv)).inv ≫ (z ▷ (W ⊗ Wv)) ≫ (λ_ (W ⊗ Wv)).hom) := by monoidal
  calc (((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom) ▷ H) ≫
        ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e)
      = ((((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom) ▷ H) ≫ (Wv ◁ χ)) ≫
          (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e := by simp only [Category.assoc]
    _ = ((Wv ◁ χ) ≫ (((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom) ▷ (W ⊗ Wv))) ≫
          (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e := by rw [MonoidalCategory.whisker_exchange]
    _ = (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e := by
        rw [hz, ← MonoidalCategory.whiskerLeft_comp, hχ]

end SymPlGH.Evaluation.Odd.Chains
