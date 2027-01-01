module

public import SymPlGH.Evaluation.Odd.Chains.LeftCapCross
public import SymPlGH.Evaluation.Odd.Chains.ChartLegMulL
public import SymPlGH.Evaluation.Odd.Chains.CapActSmul

/-!
# CapActCable

Cancellation and composition of the two cap actions (Lemma 15.17, the turned action on the second wire): the
forward and return passages of a cable cancel up to the crossing of the two blocks (`cable_sideL`), two left
actions through a crossing compose to the action of their product (`sideL_pair`), and for cap actions the product
is the action of the scaled chart (`sideL_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Chains
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Cancellation of the left side of a cable: the composed passages cancel, leaving the composite
    of the two cap actions. -/
theorem cable_sideL {T F W : C} (pt : T ⊗ W ⟶ W ⊗ T) (qt : W ⊗ T ⟶ T ⊗ W)
    (pf : F ⊗ W ⟶ W ⊗ F) (qf : W ⊗ F ⟶ F ⊗ W)
    (tf : T ⊗ F ⟶ F ⊗ T) (ft : F ⊗ T ⟶ T ⊗ F)
    (ptw : F ⊗ (T ⊗ W) ⟶ (T ⊗ W) ⊗ F) (at₁ : T ⊗ W ⟶ W) (af : F ⊗ W ⟶ W)
    (ht : pt ≫ qt = 𝟙 _) (hf : pf ≫ qf = 𝟙 _) (htf : tf ≫ ft = 𝟙 _)
    (hten : ptw = (α_ F T W).inv ≫ (ft ▷ W) ≫ (α_ T F W).hom ≫ (T ◁ pf) ≫ (α_ T W F).inv)
    (hsq : (F ◁ at₁) ≫ pf = ptw ≫ (at₁ ▷ F)) :
    ((α_ T F W).hom ≫ (T ◁ pf) ≫ (α_ T W F).inv ≫ (pt ▷ F) ≫ (α_ W T F).hom) ≫
        ((α_ W T F).inv ≫ ((qt ≫ at₁) ▷ F) ≫ (qf ≫ af)) =
      (tf ▷ W) ≫ (α_ F T W).hom ≫ (F ◁ at₁) ≫ af := by
  have e := congrArg (fun f => (tf ▷ W) ≫ (α_ F T W).hom ≫ f ≫ qf ≫ af) hsq
  simp only [hten, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    htf, id_whiskerRight, Category.id_comp, reassoc_of% hf] at e
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc, ht, id_whiskerRight, Category.id_comp]
  exact e.symm

/-- For an associative left action `la` of `m`, acting by `ct` and then by `cf` after `tf` equals
    acting by `tf ≫ (cf ⊗ ct) ≫ m`. -/
theorem sideL_pair {T F W E : C} (tf : T ⊗ F ⟶ F ⊗ T) (cf : F ⟶ E) (ct : T ⟶ E)
    (m : E ⊗ E ⟶ E) (la : E ⊗ W ⟶ W)
    (hm : (m ▷ W) ≫ la = (α_ E E W).hom ≫ (E ◁ la) ≫ la) :
    (tf ▷ W) ≫ (α_ F T W).hom ≫ (F ◁ ((ct ▷ W) ≫ la)) ≫ (cf ▷ W) ≫ la =
      ((tf ≫ (cf ⊗ₘ ct) ≫ m) ▷ W) ≫ la := by
  simp only [comp_whiskerRight, Category.assoc, hm, MonoidalCategory.whiskerLeft_comp]
  have hstr : (α_ F T W).hom ≫ (F ◁ (ct ▷ W)) ≫ (cf ▷ (E ⊗ W)) =
      ((cf ⊗ₘ ct) ▷ W) ≫ (α_ E E W).hom := by
    rw [MonoidalCategory.tensorHom_def']
    monoidal
  rw [← Category.assoc ((cf ⊗ₘ ct) ▷ W), ← hstr]
  simp only [Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc]

/-- Capping the left side of the turned action gives `c` times the cap, when the paired cups
    satisfy the scalar relation `hχ`. -/
theorem sideL_cap [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {T F W V : C} (tf : T ⊗ F ⟶ F ⊗ T) (cf : F ⟶ W ⊗ V) (ct : T ⟶ W ⊗ V)
    (ev : V ⊗ W ⟶ 𝟙_ C) (χ : T ⊗ F ⟶ W ⊗ V) (c : ℂ)
    (hχ : tf ≫ (cf ⊗ₘ ct) ≫ ((α_ W V (W ⊗ V)).hom ≫ (W ◁ (α_ V W V).inv) ≫ (W ◁ (ev ▷ V)) ≫
      (W ◁ (λ_ V).hom)) = c • χ) :
    let m := (W ⊗ V) ◁ (ρ_ W).hom ≫ dualLeftAct ev ≫ (ρ_ W).inv
    (tf ▷ (W ⊗ 𝟙_ C)) ≫ (α_ F T (W ⊗ 𝟙_ C)).hom ≫
        (F ◁ ((ct ▷ (W ⊗ 𝟙_ C)) ≫ m)) ≫ (cf ▷ (W ⊗ 𝟙_ C)) ≫ m =
      c • ((χ ▷ (W ⊗ 𝟙_ C)) ≫ m) := by
  intro m
  have hm := leftAct_conj_mul _ _ (ρ_ W) (leftActEv_mul ev)
  refine (sideL_pair tf cf ct _ m hm).trans ?_
  rw [hχ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

end SymPlGH.Evaluation.Odd.Chains
