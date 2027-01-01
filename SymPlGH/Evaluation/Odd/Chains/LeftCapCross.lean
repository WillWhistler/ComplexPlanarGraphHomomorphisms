module

public import SymPlGH.Evaluation.Odd.Chains.TurnedSideCommRight
public import SymPlGH.Evaluation.Odd.Chains.ChartLegMulL
public import SymPlGH.Evaluation.Odd.Chains.RightActCompress
public import SymPlGH.Decision.Spaces.Pair.NaturalCategory
public import SymPlGH.Evaluation.Odd.Chains.MidActRightComm

/-!
# A turned right action through a cap commutes with the left leg of a chart when the charts cross
(Lemma 15.17)

See Lemma 15.17 (the left leg of `J` acts by the left action on `S`; a vacuum returns over the letter, then
acts from the left).

The mirror of `ModuleCross`. For a detector `X` and a map `T : Xw ⊗ M → M` natural for it, the return of `X` over
`M` after `T` is `T` after the return over `Xw ⊗ M` (`natural_return`). For `ev : Wᵛ W → 1`, the left action
`dualLeftAct ev` of `W Wᵛ` on `W`, moved to `M ≅ W`, is an action for the product of `W Wᵛ` through the cap
(`leftCapMoved_mul`); a block returning over `M` and acting from the left by its chart `ψ` commutes with the left
action of a chart `χ` when `(ψ ⊗ χ) m = p (χ ⊗ ψ) m` through a unitary `p` and the return passage is natural for
that action (`leftCap_rightLeftComm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

universe u v

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A left action moved along an isomorphism of the acted object is an action.** -/
theorem leftAct_conj_mul {E M W : C} (mE : E ⊗ E ⟶ E) (la : E ⊗ W ⟶ W) (u : M ≅ W)
    (hla : (mE ▷ W) ≫ la = (α_ E E W).hom ≫ (E ◁ la) ≫ la) :
    (mE ▷ M) ≫ ((E ◁ u.hom) ≫ la ≫ u.inv) =
      (α_ E E M).hom ≫ (E ◁ ((E ◁ u.hom) ≫ la ≫ u.inv)) ≫ ((E ◁ u.hom) ≫ la ≫ u.inv) := by
  have hi : (E ◁ u.inv) ≫ (E ◁ u.hom) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, u.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  calc (mE ▷ M) ≫ ((E ◁ u.hom) ≫ la ≫ u.inv) = ((E ⊗ E) ◁ u.hom) ≫ ((mE ▷ W) ≫ la) ≫ u.inv := by
        rw [← whisker_exchange_assoc]
        simp only [Category.assoc]
    _ = ((E ⊗ E) ◁ u.hom) ≫ (α_ E E W).hom ≫ (E ◁ la) ≫ la ≫ u.inv := by
        rw [hla]
        simp only [Category.assoc]
    _ = (α_ E E M).hom ≫ (E ◁ (E ◁ u.hom)) ≫ (E ◁ la) ≫ ((E ◁ u.inv) ≫ (E ◁ u.hom)) ≫ la ≫ u.inv := by
        rw [hi, Category.id_comp, associator_naturality_right_assoc]
    _ = _ := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The left action of `W Wᵛ` on `W` through the cap, moved to `M ≅ W`, is an action for the product through the
cap.** -/
theorem leftCapMoved_mul {W Wv M : C} (ev : Wv ⊗ W ⟶ 𝟙_ C) (u : M ≅ W) :
    (((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom)) ▷ M) ≫
        (((W ⊗ Wv) ◁ u.hom) ≫ dualLeftAct ev ≫ u.inv) =
      (α_ (W ⊗ Wv) (W ⊗ Wv) M).hom ≫ ((W ⊗ Wv) ◁ (((W ⊗ Wv) ◁ u.hom) ≫ dualLeftAct ev ≫ u.inv)) ≫
        (((W ⊗ Wv) ◁ u.hom) ≫ dualLeftAct ev ≫ u.inv) :=
  leftAct_conj_mul _ (dualLeftAct ev) u (leftActEv_mul ev)

/-- **The left action through the cap of a chart fixed by `z` on the left of its output is fixed by `z` on the left
of its output.** -/
theorem leftCap_lact_absorb {H W Wv : C} (χ : H ⟶ W ⊗ Wv) (ev : Wv ⊗ W ⟶ 𝟙_ C) (z : 𝟙_ C ⟶ 𝟙_ C)
    (hχ : χ ≫ lact z (W ⊗ Wv) = χ) :
    ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom) ≫ lact z W =
      (χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom := by
  have e : ((α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom) ≫ lact z W =
      lact z ((W ⊗ Wv) ⊗ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom :=
    (lact_natural z _).symm
  rw [Category.assoc, e, lact_tensor, ← Category.assoc, ← comp_whiskerRight, hχ]

/-- **The left action through the cap, moved to `W ⊗ 𝟙` by the unitor.** -/
theorem leftCap_unitor_move {H W Wv : C} (χ : H ⟶ W ⊗ Wv) (ev : Wv ⊗ W ⟶ 𝟙_ C) :
    (H ◁ (ρ_ W).hom) ≫ ((χ ▷ W) ≫ (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom) ≫ (ρ_ W).inv =
      (χ ▷ (W ⊗ 𝟙_ C)) ≫ ((W ⊗ Wv) ◁ (ρ_ W).hom) ≫ dualLeftAct ev ≫ (ρ_ W).inv := by
  unfold dualLeftAct
  rw [← whisker_exchange_assoc]
  simp only [Category.assoc]

/-- **A left action through a chart into a pad**: if the action after the pad `pu` is `X`, the action of `ψ ≫ pu`
is `(ψ ▷ d) ≫ X`. -/
theorem leftAct_of_pad {d M M' D T : C} (pu : M ⟶ M') (la : M' ⊗ d ⟶ T) (X : M ⊗ d ⟶ T) (ψ : D ⟶ M)
    (hpu : (pu ▷ d) ≫ la = X) : ((ψ ≫ pu) ▷ d) ≫ la = (ψ ▷ d) ≫ X := by
  rw [comp_whiskerRight, Category.assoc, hpu]

/-- **A whisker on the left and a whisker on the right exchange in front of a map.** -/
theorem front_exchange_left {A A' B B' Z Z' : C} (f : A ⟶ A') (r : B ⟶ B') (L : A' ⊗ B' ⟶ Z) (M : Z ⟶ Z') :
    (A ◁ r) ≫ ((f ▷ B') ≫ L) ≫ M = (f ▷ B) ≫ (A' ◁ r) ≫ L ≫ M := by
  rw [← Category.assoc, ← Category.assoc, whisker_exchange]
  simp only [Category.assoc]

end Monoidal

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The return of a detector over a natural map**: for `T : Xw ⊗ M → M` natural for `X`,
`(T ▷ X) r_M† = α (Xw ◁ r_M†) α⁻¹ (r_(Xw)† ▷ M) α (X ◁ T)`. -/
theorem natural_return (X : DetectorPassage d) {Xw M : C} {T : Xw ⊗ M ⟶ M} (h : X.Natural T) :
    (T ▷ X.obj) ≫ d.adjoint (X.pass M) = (α_ Xw M X.obj).hom ≫ (Xw ◁ d.adjoint (X.pass M)) ≫
      (α_ Xw X.obj M).inv ≫ (d.adjoint (X.pass Xw) ▷ M) ≫ (α_ X.obj Xw M).hom ≫ (X.obj ◁ T) := by
  unfold DetectorPassage.Natural at h
  have h1 : (d.adjoint (X.pass Xw) ▷ M) ≫ (X.pass Xw ▷ M) = 𝟙 _ := by
    rw [← comp_whiskerRight, X.unitary, id_whiskerRight]
  have h2 : (Xw ◁ d.adjoint (X.pass M)) ≫ (Xw ◁ X.pass M) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, X.unitary, MonoidalCategory.whiskerLeft_id]
  have hRP : ((α_ Xw M X.obj).hom ≫ (Xw ◁ d.adjoint (X.pass M)) ≫ (α_ Xw X.obj M).inv ≫
      (d.adjoint (X.pass Xw) ▷ M) ≫ (α_ X.obj Xw M).hom) ≫ X.pass (Xw ⊗ M) = 𝟙 _ := by
    rw [X.tensor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, reassoc_of% h1, reassoc_of% h2,
      Iso.hom_inv_id]
  have e : ((α_ Xw M X.obj).hom ≫ (Xw ◁ d.adjoint (X.pass M)) ≫ (α_ Xw X.obj M).inv ≫
      (d.adjoint (X.pass Xw) ▷ M) ≫ (α_ X.obj Xw M).hom) ≫ (X.obj ◁ T ≫ X.pass M) = T ▷ X.obj := by
    rw [h, ← Category.assoc, hRP, Category.id_comp]
  have h3 : X.pass M ≫ d.adjoint (X.pass M) = 𝟙 _ := X.unitary' M
  rw [← e]
  simp only [Category.assoc]
  erw [h3, Category.comp_id]

/-- **A block returning over `M` and acting by its chart through the cap commutes with the left action of a chart
through the cap** (Lemma 15.17): with `la = (W Wᵛ ◁ u) dualLeftAct ev u⁻¹` on `M ≅ W`, if the charts
cross, `(ψ ⊗ χ) m = r_(Xw) (χ ⊗ ψ) m`, and the passage of `X` is natural for the action of `χ`, then
`r_M† ((ψ ▷ M) la)` commutes with `(χ ▷ M) la`. -/
theorem leftCap_rightLeftComm (X : DetectorPassage d) {W Wv M Xw : C} (ev : Wv ⊗ W ⟶ 𝟙_ C) (u : M ≅ W)
    (χ : Xw ⟶ W ⊗ Wv) (ψ : X.obj ⟶ W ⊗ Wv)
    (hc : (ψ ⊗ₘ χ) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom)) =
      X.pass Xw ≫ (χ ⊗ₘ ψ) ≫
        ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom)))
    (hn : X.Natural ((χ ▷ M) ≫ ((W ⊗ Wv) ◁ u.hom) ≫ dualLeftAct ev ≫ u.inv)) :
    RightLeftComm (d.adjoint (X.pass M) ≫ (ψ ▷ M) ≫ ((W ⊗ Wv) ◁ u.hom) ≫ dualLeftAct ev ≫ u.inv)
      ((χ ▷ M) ≫ ((W ⊗ Wv) ◁ u.hom) ≫ dualLeftAct ev ≫ u.inv) := by
  have hcross : (χ ⊗ₘ ψ) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫
      (W ◁ (λ_ Wv).hom)) = d.adjoint (X.pass Xw) ≫ (ψ ⊗ₘ χ) ≫
        ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom)) := by
    rw [hc]
    simp only [Category.assoc, reassoc_of% (X.unitary Xw)]
  have hpf := natural_return X hn
  have k := turnRightAct_leftLeg_comm (leftCapMoved_mul ev u) χ ψ (d.adjoint (X.pass M))
    (d.adjoint (X.pass Xw)) hpf hcross
  unfold RightLeftComm
  unfold turnRightAct at k
  simpa only [Category.assoc] using k

end Dagger

end SymPlGH.Evaluation.Odd.Chains
