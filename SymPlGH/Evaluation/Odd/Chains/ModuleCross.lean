module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import SymPlGH.Evaluation.Odd.Chains.ChartLegMul
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Two right actions through an algebra cross when their charts cross in the algebra (Lemma 15.17)

Lemma 15.17 (the right leg of `J` acts by the right action on `Sᵛ`), Lemma 15.17 (a block
acts by the right action of its chart).

For a right module `ra : Wd ⊗ M → Wd` of a product `mul` on `M`, the right actions `(Wd ◁ f) ≫ ra` of maps into `M`
compose as the right action of their product (`moduleAct_comp`). So two such actions, of `φ : H → M` and
`ψ : D → M`, cross through a passage `p : D ⊗ H → H ⊗ D` when `(ψ ⊗ φ) mul = p (φ ⊗ ψ) mul`
(`moduleAct_cross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Wd M : C} (ra : Wd ⊗ M ⟶ Wd) (mul : M ⊗ M ⟶ M)

/-- **The right actions of two maps into a module compose as the right action of their product.** -/
theorem moduleAct_comp (hmod : (ra ▷ M) ≫ ra = (α_ Wd M M).hom ≫ (Wd ◁ mul) ≫ ra) {X Y : C} (f : X ⟶ M)
    (g : Y ⟶ M) :
    (((Wd ◁ f) ≫ ra) ▷ Y) ≫ (Wd ◁ g) ≫ ra = (α_ Wd X Y).hom ≫ (Wd ◁ ((f ⊗ₘ g) ≫ mul)) ≫ ra := by
  have e : (ra ▷ Y) ≫ (Wd ◁ g) ≫ ra = ((Wd ⊗ M) ◁ g) ≫ (α_ Wd M M).hom ≫ (Wd ◁ mul) ≫ ra := by
    rw [← hmod, ← Category.assoc, ← whisker_exchange, Category.assoc]
  calc (((Wd ◁ f) ≫ ra) ▷ Y) ≫ (Wd ◁ g) ≫ ra = ((Wd ◁ f) ▷ Y) ≫ (ra ▷ Y) ≫ (Wd ◁ g) ≫ ra := by
        rw [comp_whiskerRight, Category.assoc]
    _ = ((Wd ◁ f) ▷ Y) ≫ ((Wd ⊗ M) ◁ g) ≫ (α_ Wd M M).hom ≫ (Wd ◁ mul) ≫ ra := by rw [e]
    _ = (α_ Wd X Y).hom ≫ (Wd ◁ ((f ⊗ₘ g) ≫ mul)) ≫ ra := by
        simp only [MonoidalCategory.whiskerLeft_comp, tensorHom_def, Category.assoc]
        monoidal

/-- **Two right actions through a module cross when their charts cross in the algebra** (Lemma 15.17):
`(ψ ⊗ φ) mul = p (φ ⊗ ψ) mul` gives that the action of `φ` and then of `ψ`, after `p`, is the action of `ψ` and
then of `φ`. -/
theorem moduleAct_cross (hmod : (ra ▷ M) ≫ ra = (α_ Wd M M).hom ≫ (Wd ◁ mul) ≫ ra) {H D : C} (φ : H ⟶ M)
    (ψ : D ⟶ M) (p : D ⊗ H ⟶ H ⊗ D) (hc : (ψ ⊗ₘ φ) ≫ mul = p ≫ (φ ⊗ₘ ψ) ≫ mul) :
    (α_ Wd D H).hom ≫ (Wd ◁ p) ≫ (α_ Wd H D).inv ≫ (((Wd ◁ φ) ≫ ra) ▷ D) ≫ (Wd ◁ ψ) ≫ ra =
      (((Wd ◁ ψ) ≫ ra) ▷ H) ≫ (Wd ◁ φ) ≫ ra := by
  rw [moduleAct_comp ra mul hmod φ ψ, moduleAct_comp ra mul hmod ψ φ, hc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- **A crossing of two right actions carried along an isomorphism of the acted object.** -/
theorem moduleCross_conj {d Wv' H D : C} (u : d ≅ Wv') (r : Wv' ⊗ H ⟶ Wv') (a : Wv' ⊗ D ⟶ Wv') (p : D ⊗ H ⟶ H ⊗ D)
    (h : (α_ Wv' D H).hom ≫ (Wv' ◁ p) ≫ (α_ Wv' H D).inv ≫ (r ▷ D) ≫ a = (a ▷ H) ≫ r) :
    (α_ d D H).hom ≫ (d ◁ p) ≫ (α_ d H D).inv ≫ (((u.hom ▷ H) ≫ r ≫ u.inv) ▷ D) ≫ ((u.hom ▷ D) ≫ a ≫ u.inv) =
      (((u.hom ▷ D) ≫ a ≫ u.inv) ▷ H) ≫ ((u.hom ▷ H) ≫ r ≫ u.inv) := by
  have e : (α_ d D H).hom ≫ (d ◁ p) ≫ (α_ d H D).inv ≫ ((u.hom ▷ H) ▷ D) =
      ((u.hom ▷ D) ▷ H) ≫ (α_ Wv' D H).hom ≫ (Wv' ◁ p) ≫ (α_ Wv' H D).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  have hr : ((u.inv ▷ D) ≫ (u.hom ▷ D)) = 𝟙 _ := by rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  have hh : ((u.inv ▷ H) ≫ (u.hom ▷ H)) = 𝟙 _ := by rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  calc _ = ((α_ d D H).hom ≫ (d ◁ p) ≫ (α_ d H D).inv ≫ ((u.hom ▷ H) ▷ D)) ≫ (r ▷ D) ≫
        ((u.inv ▷ D) ≫ (u.hom ▷ D)) ≫ a ≫ u.inv := by simp only [comp_whiskerRight, Category.assoc]
    _ = ((u.hom ▷ D) ▷ H) ≫ ((α_ Wv' D H).hom ≫ (Wv' ◁ p) ≫ (α_ Wv' H D).inv ≫ (r ▷ D) ≫ a) ≫ u.inv := by
        rw [e, hr]; simp only [Category.id_comp, Category.assoc]
    _ = ((u.hom ▷ D) ▷ H) ≫ ((a ▷ H) ≫ r) ≫ u.inv := by rw [h]
    _ = _ := by simp only [comp_whiskerRight, Category.assoc, reassoc_of% hh]

/-- **The right leg of a chart through a cap crosses the right action of a block through the cap**
(Lemma 15.17), both moved to `Wv ⊗ 𝟙` by the unitor: the leg `(Wv ◁ χ) ≫ f ≫ e` absorbs `e` (`hcut`), the block acts as
`(Wv ◁ ψ) ≫ f` (`hact`), and `(ψ ⊗ χ) m = p (χ ⊗ ψ) m` for the product `m` of `W ⊗ Wv` through the cap. -/
theorem rightCap_cross {Wv W H D : C} (ev : Wv ⊗ W ⟶ 𝟙_ C) (e : Wv ⟶ Wv) (χ : H ⟶ W ⊗ Wv) (ψ : D ⟶ W ⊗ Wv)
    (p : D ⊗ H ⟶ H ⊗ D) (actD : (Wv ⊗ 𝟙_ C) ⊗ D ⟶ Wv ⊗ 𝟙_ C)
    (hcut : (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e =
      (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)
    (hact : actD = ((ρ_ Wv).hom ▷ D) ≫ ((Wv ◁ ψ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ≫ (ρ_ Wv).inv)
    (hc : (ψ ⊗ₘ χ) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom)) =
      p ≫ (χ ⊗ₘ ψ) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom))) :
    (α_ (Wv ⊗ 𝟙_ C) D H).hom ≫ ((Wv ⊗ 𝟙_ C) ◁ p) ≫ (α_ (Wv ⊗ 𝟙_ C) H D).inv ≫
        ((((ρ_ Wv).hom ▷ H) ≫ ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) ≫ (ρ_ Wv).inv) ▷ D) ≫
          actD =
      (actD ▷ H) ≫ (((ρ_ Wv).hom ▷ H) ≫ ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) ≫
        (ρ_ Wv).inv) := by
  have hmod : (((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ▷ (W ⊗ Wv)) ≫
      ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) = (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).hom ≫
        (Wv ◁ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom))) ≫
          ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) := by
    rw [rightActEv_mul ev, Iso.hom_inv_id_assoc]
  rw [hcut, hact]
  exact moduleCross_conj (ρ_ Wv) _ _ _ (moduleAct_cross _ _ hmod χ ψ p hc)

/-- **A right action through a chart into a pad, read on the acted object moved by an isomorphism**: if the right
action `ra'` after the pad `pu` is `f` moved by `u`, then the action of `ψ ≫ pu` is that of `ψ` through `f` moved by
`u`. -/
theorem act_of_pad {d Wv' M M' D : C} (u : d ≅ Wv') (pu : M ⟶ M') (ra' : d ⊗ M' ⟶ d) (f : Wv' ⊗ M ⟶ Wv')
    (ψ : D ⟶ M) (hpu : (d ◁ pu) ≫ ra' = (u.hom ▷ M) ≫ f ≫ u.inv) :
    (d ◁ (ψ ≫ pu)) ≫ ra' = (u.hom ▷ D) ≫ ((Wv' ◁ ψ) ≫ f) ≫ u.inv := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hpu, whisker_exchange_assoc]
  simp only [Category.assoc]

/-- **The right leg of a chart through a cap absorbs the position on its output** when the chart is cut on the right
by it: `χ ρ⁻¹ ((W ⊗ Wv) ◁ z) ρ = χ` gives `(Wv ◁ χ) f e = (Wv ◁ χ) f` for `e = ρ⁻¹ (Wv ◁ z) ρ`. -/
theorem legR_out_absorb {Wv W H : C} (χ : H ⟶ W ⊗ Wv) (ev : Wv ⊗ W ⟶ 𝟙_ C) (z : 𝟙_ C ⟶ 𝟙_ C)
    (hχ : χ ≫ (ρ_ (W ⊗ Wv)).inv ≫ ((W ⊗ Wv) ◁ z) ≫ (ρ_ (W ⊗ Wv)).hom = χ) (e : Wv ⟶ Wv)
    (he : e = (ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom) :
    (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e =
      (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom := by
  subst he
  have h1 : (λ_ Wv).hom ≫ (ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom =
      (𝟙_ C ◁ ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom)) ≫ (λ_ Wv).hom :=
    (leftUnitor_naturality _).symm
  have h2 : (ev ▷ Wv) ≫ (𝟙_ C ◁ ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom)) =
      ((Wv ⊗ W) ◁ ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom)) ≫ (ev ▷ Wv) :=
    (whisker_exchange ev _).symm
  have h3 : (α_ Wv W Wv).inv ≫ ((Wv ⊗ W) ◁ ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom)) =
      (Wv ◁ (W ◁ ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom))) ≫ (α_ Wv W Wv).inv :=
    (associator_inv_naturality_right _ _ _).symm
  have h4 : W ◁ ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom) =
      (ρ_ (W ⊗ Wv)).inv ≫ ((W ⊗ Wv) ◁ z) ≫ (ρ_ (W ⊗ Wv)).hom := by monoidal
  calc (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ (ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom
      = (Wv ◁ χ) ≫ ((α_ Wv W Wv).inv ≫ ((Wv ⊗ W) ◁ ((ρ_ Wv).inv ≫ (Wv ◁ z) ≫ (ρ_ Wv).hom))) ≫ (ev ▷ Wv) ≫
          (λ_ Wv).hom := by rw [h1, reassoc_of% h2]; simp only [Category.assoc]
    _ = (Wv ◁ (χ ≫ (ρ_ (W ⊗ Wv)).inv ≫ ((W ⊗ Wv) ◁ z) ≫ (ρ_ (W ⊗ Wv)).hom)) ≫ (α_ Wv W Wv).inv ≫
          (ev ▷ Wv) ≫ (λ_ Wv).hom := by
        rw [h3, ← h4]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [hχ]

end SymPlGH.Evaluation.Odd.Chains
