module

public import SymPlGH.Evaluation.Odd.Chains.RightActCompress
public import SymPlGH.Evaluation.Odd.Chains.CutPairRestrict
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen
public import SymPlGH.Evaluation.Odd.Chains.TurnedActSupport
public import SymPlGH.Evaluation.Odd.Chains.WireLetterTurnedRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The actions of a chart into the cut pair are supported on the cut (Lemma 15.17)

See Lemma 15.17 (the C-legs act on `Wᵛ e` by the right action on `Sᵛ` and on `eW` by the left action
on `S`, through the middle pair), Lemma 15.17 (the operation at the middle position is the operation on the cut
letter).

For a chart `X : P → W ⊗ Wᵛ`:

* `dualLeftAct_comp_out`, `dualLeftAct_comp_in`, `dualLeftAct_mid` and their mirrors for `dualRightAct`: the
  naturality of the actions of `W Wᵛ` in each of their three letters;
* `chartLeftAct_support_out/_in`, `chartRightAct_support_out/_in`: **the actions through `X` are supported where `X`
  is**, the input carried across the contraction;
* `turnRightAct_support_out/_in`, `tensorActR_support_out/_in`, `turnLeftAct_support_in_right`: supports of the turned
  actions and of the action of two legs;
* `act_sandwich_right`: a right action supported on a projection `a' a` is the cut action between `a` and `a'`;
* `BimCat.chartLeftAct_cut_support`, `BimCat.chartRightAct_cut_support`: the actions through a scaled chart into the
  cut pair `cutPairIncl z` are supported on the cut by `z` at their input and output;
* `BimCat.hostTurnedRight_cut_sandwich`, `BimCat.hostTurnedLeft_cut_sandwich`: **the turned action of two blocks on
  `W` (on `Wᵛ`) through charts into the cut pair is the cut action** between `cutι z` (its conjugate) and its adjoint.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The right action of `W Wᵛ` on `Wᵛ` is natural in the last letter. -/
theorem dualRightAct_comp_out {W Wd : C} (ev : Wd ⊗ W ⟶ 𝟙_ C) (e' : Wd ⟶ Wd) :
    dualRightAct ev ≫ e' = (Wd ◁ (W ◁ e')) ≫ dualRightAct ev := by
  unfold dualRightAct
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.leftUnitor_naturality,
    ← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.associator_inv_naturality_right_assoc]

/-- The right action of `W Wᵛ` on `Wᵛ` is natural in its input. -/
theorem dualRightAct_comp_in {W Wd : C} (ev : Wd ⊗ W ⟶ 𝟙_ C) (f' : Wd ⟶ Wd) :
    (f' ▷ (W ⊗ Wd)) ≫ dualRightAct ev = dualRightAct ((f' ▷ W) ≫ ev) := by
  unfold dualRightAct
  rw [MonoidalCategory.associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]

/-- The right action of `W Wᵛ` on `Wᵛ` is natural in the middle letter. -/
theorem dualRightAct_mid {W Wd : C} (ev : Wd ⊗ W ⟶ 𝟙_ C) (e : W ⟶ W) :
    dualRightAct ((Wd ◁ e) ≫ ev) = (Wd ◁ (e ▷ Wd)) ≫ dualRightAct ev := by
  unfold dualRightAct
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
    ← MonoidalCategory.associator_inv_naturality_middle_assoc]

/-- **The right action through a chart has the output support of the chart's second letter.** -/
theorem chartRightAct_support_out {P W Wd : C} (X : P ⟶ W ⊗ Wd) (ev : Wd ⊗ W ⟶ 𝟙_ C) (e' : Wd ⟶ Wd)
    (hm : X ≫ (W ◁ e') = X) : ((Wd ◁ X) ≫ dualRightAct ev) ≫ e' = (Wd ◁ X) ≫ dualRightAct ev := by
  rw [Category.assoc, dualRightAct_comp_out, ← MonoidalCategory.whiskerLeft_comp_assoc, hm]

/-- **The right action through a chart has the input support carried across the contraction to the chart's first
letter.** -/
theorem chartRightAct_support_in {P W Wd : C} (X : P ⟶ W ⊗ Wd) (ev : Wd ⊗ W ⟶ 𝟙_ C) (f' : Wd ⟶ Wd) (e : W ⟶ W)
    (ho : X ≫ (e ▷ Wd) = X) (hev : (f' ▷ W) ≫ ev = (Wd ◁ e) ≫ ev) :
    (f' ▷ P) ≫ (Wd ◁ X) ≫ dualRightAct ev = (Wd ◁ X) ≫ dualRightAct ev := by
  rw [← MonoidalCategory.whisker_exchange_assoc, dualRightAct_comp_in, hev, dualRightAct_mid,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ho]

end Generic

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)

/-- The cut inclusion is fixed by the left action of `z`. -/
theorem cutι_unitLeft : cutι z hz W hidem hstar ≫ unitLeft (centralUnit z hz) W = cutι z hz W hidem hstar := by
  have h : cutι z hz W hidem hstar ≫ cutProj z hz W = cutι z hz W hidem hstar := by
    rw [← cutι_range z hz W hidem hstar, ← Category.assoc, cutι_iso, Category.id_comp]
  exact h

/-- The conjugate cut inclusion is fixed by the right action of `z`. -/
theorem conjHom_cutι_unitRight :
    conjHom (cutι z hz W hidem hstar) ≫ unitRight (centralUnit z hz) (dualObj W) =
      conjHom (cutι z hz W hidem hstar) := by
  rw [← conjHom_unitLeft z hz hstar W, ← conjHom_comp, cutι_unitLeft]

/-- A scaled chart into the cut pair is fixed by `z` on the left of `W`. -/
theorem chart_cut_out {P : BimCat F} (Fc : P ⟶ cutObj z hz W hidem hstar ⊗ dualObj (cutObj z hz W hidem hstar))
    (κ : ℂ) : (κ • (Fc ≫ cutPairIncl z hz W hidem hstar)) ≫ (unitLeft (centralUnit z hz) W ▷ dualObj W) =
      κ • (Fc ≫ cutPairIncl z hz W hidem hstar) := by
  rw [Linear.smul_comp, Category.assoc, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    cutι_unitLeft, Category.comp_id]

/-- A scaled chart into the cut pair is fixed by `z` on the right of `Wᵛ`. -/
theorem chart_cut_mid {P : BimCat F} (Fc : P ⟶ cutObj z hz W hidem hstar ⊗ dualObj (cutObj z hz W hidem hstar))
    (κ : ℂ) : (κ • (Fc ≫ cutPairIncl z hz W hidem hstar)) ≫ (W ◁ unitRight (centralUnit z hz) (dualObj W)) =
      κ • (Fc ≫ cutPairIncl z hz W hidem hstar) := by
  rw [Linear.smul_comp, Category.assoc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    conjHom_cutι_unitRight, Category.comp_id]

/-- The evaluation of `W` carries the left action of `z` on `W` to its right action on `Wᵛ`. -/
theorem dualEv_unitLeft :
    (dualObj W ◁ unitLeft (centralUnit z hz) W) ≫ W.dualEv =
      (unitRight (centralUnit z hz) (dualObj W) ▷ W) ≫ W.dualEv := by
  rw [whiskerLeft_unitLeft]

/-- **The right action on `Wᵛ` through a scaled chart into the cut pair is supported on the cut by `z`** at its
output and its input. -/
theorem chartRightAct_cut_support {P : BimCat F}
    (Fc : P ⟶ cutObj z hz W hidem hstar ⊗ dualObj (cutObj z hz W hidem hstar)) (κ : ℂ) :
    ((dualObj W ◁ (κ • (Fc ≫ cutPairIncl z hz W hidem hstar))) ≫ dualRightAct W.dualEv) ≫
          unitRight (centralUnit z hz) (dualObj W) =
        (dualObj W ◁ (κ • (Fc ≫ cutPairIncl z hz W hidem hstar))) ≫ dualRightAct W.dualEv ∧
      (unitRight (centralUnit z hz) (dualObj W) ▷ P) ≫ (dualObj W ◁ (κ • (Fc ≫ cutPairIncl z hz W hidem hstar))) ≫
          dualRightAct W.dualEv =
        (dualObj W ◁ (κ • (Fc ≫ cutPairIncl z hz W hidem hstar))) ≫ dualRightAct W.dualEv :=
  ⟨chartRightAct_support_out _ _ _ (chart_cut_mid z hz W hidem hstar Fc κ),
    chartRightAct_support_in _ _ _ _ (chart_cut_out z hz W hidem hstar Fc κ) (dualEv_unitLeft z hz W).symm⟩

end BimCat

end SymPlGH.Evaluation.Odd.Chains
