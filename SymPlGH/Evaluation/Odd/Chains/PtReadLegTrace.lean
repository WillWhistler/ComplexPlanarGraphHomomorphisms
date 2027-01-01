module

public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead

/-!
# The trace of a left leg from a chart, read at the points of a reference (Lemma 15.17)

Lemma 15.17 (the trace of the action of the pad algebra on the cut wire is its counit read through the
chart), Lemma 15.16 (the action of `E = M Mᵛ` on `M` by contracting `Mᵛ M`).

For a reading at the points of a reference (`PtRead`), a chart `χ : H → W Wᵛ` and the left leg
`l = (χ ▷ W) α (W ◁ ev) ρ e` that contracts `Wᵛ W` by an evaluation `ev` read as the coordinate pairing and cuts by a
map `e` read as the projection onto one point `t₀`, the passage of the points past `W` being unitary:

* `PtRead.rd_legTail`: the tail `α (W ◁ ev) ρ e` reads as the indicator of `t₀` and of the pairing of the coordinates;
* `PtRead.trace_legL`: **the trace of the left leg at the coordinate `b` of `H`** is the trace of the chart,
  `Σ_x l_t(x | b, x) = [t = t₀] Σ_x χ_t((x, x) | b)`: the counit of `W Wᵛ` read through the chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

variable {W Wv : C}

/-- **The tail of a left leg**: the evaluation of `Wᵛ W` beside `W`, the right unitor and the cut. -/
abbrev legTail (ev : Wv ⊗ W ⟶ 𝟙_ C) (e : W ⟶ W) : (W ⊗ Wv) ⊗ W ⟶ W :=
  (α_ W Wv W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom ≫ e

/-- **The tail of a left leg reads as the cut and the coordinate pairing**: when the passage of the points past `W` is
unitary, the evaluation reads as the pairing `δ_(s s') δ(σ y, x)` along `σ : ι Wᵛ ≃ ι W`, the right unitor as the
first coordinate and the cut as the projection onto the point `t₀`. -/
theorem rd_legTail (hW : K.wire W) (hWv : K.wire Wv) {ev : Wv ⊗ W ⟶ 𝟙_ C} {e : W ⟶ W}
    (hev : K.act ev) (hρ : K.act (ρ_ W).hom) (he : K.act e) (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt)
    (hP : ∀ (t t' : K.Pt) (x x' : K.ι W), ∑ z, ∑ s, star (K.pass W (z, s) (t, x)) * K.pass W (z, s) (t', x') =
      if t = t' ∧ x = x' then 1 else 0) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hρr : ∀ u w, K.rd (ρ_ W).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens W (𝟙_ C) w.2).1 then 1 else 0)
    (her : ∀ u w, K.rd e u w = if u.1 = t₀ ∧ w.1 = t₀ ∧ u.2 = w.2 then 1 else 0)
    (t t' : K.Pt) (x : K.ι W) (a : K.ι W) (c : K.ι Wv) (d : K.ι W) :
    K.rd (legTail ev e) (t, x) (t', K.pt (W ⊗ Wv) W (K.pt W Wv a c) d) =
      if t = t₀ ∧ t' = t₀ ∧ a = x ∧ σ c = d then 1 else 0 := by
  -- the evaluation beside `W`
  have h1 : ∀ (u : K.Pt × K.ι (W ⊗ 𝟙_ C)) (w : K.Pt × K.ι (W ⊗ (Wv ⊗ W))), K.rd (W ◁ ev) u w =
      if u.1 = w.1 ∧ (K.tens W (𝟙_ C) u.2).1 = (K.tens W (Wv ⊗ W) w.2).1 ∧
        σ (K.tens Wv W (K.tens W (Wv ⊗ W) w.2).2).1 = (K.tens Wv W (K.tens W (Wv ⊗ W) w.2).2).2 then 1 else 0 := by
    intro u w
    rw [K.rd_whiskerLeft hW hev]
    simp only [hevr, mul_ite, mul_one, mul_zero, ite_and]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hq : σ (K.tens Wv W (K.tens W (Wv ⊗ W) w.2).2).1 = (K.tens Wv W (K.tens W (Wv ⊗ W) w.2).2).2
    · simp only [hq, ite_true]
      rw [hP]
      by_cases h₁ : u.1 = w.1 <;> by_cases h₂ : (K.tens W (𝟙_ C) u.2).1 = (K.tens W (Wv ⊗ W) w.2).1 <;>
        simp [h₁, h₂]
    · simp [hq]
  -- the right unitor and the cut
  have h2 : ∀ u : K.Pt × K.ι (W ⊗ 𝟙_ C), K.rd ((ρ_ W).hom ≫ e) (t, x) u =
      if t = t₀ ∧ u.1 = t₀ ∧ x = (K.tens W (𝟙_ C) u.2).1 then 1 else 0 := by
    intro u
    rw [K.rd_comp hρ he, Matrix.mul_apply, K.sum_pair]
    simp only [her, hρr, ite_mul, one_mul, zero_mul, ite_and]
    by_cases ht : t = t₀
    · by_cases hu : u.1 = t₀
      · simp [ht, hu, Finset.sum_ite_eq, Finset.sum_ite_eq']
      · simp [ht, hu, Finset.sum_ite_eq, Finset.sum_ite_eq']
        intro h
        exact absurd h.symm hu
    · simp [ht]
  -- the evaluation, the right unitor and the cut
  have h3 : ∀ w : K.Pt × K.ι (W ⊗ (Wv ⊗ W)), K.rd ((W ◁ ev) ≫ (ρ_ W).hom ≫ e) (t, x) w =
      if t = t₀ ∧ w.1 = t₀ ∧ (K.tens W (Wv ⊗ W) w.2).1 = x ∧
        σ (K.tens Wv W (K.tens W (Wv ⊗ W) w.2).2).1 = (K.tens Wv W (K.tens W (Wv ⊗ W) w.2).2).2 then 1 else 0 := by
    intro w
    rw [K.rd_comp (K.act_whiskerLeft hW hev) (K.act_comp hρ he), Matrix.mul_apply, K.sum_pair]
    simp only [K.sum_tens W (𝟙_ C), h2, h1, K.tens_pt]
    simp only [ite_mul, one_mul, zero_mul, ite_and]
    have hc : Fintype.card (K.ι (𝟙_ C)) = 1 := Fintype.card_eq_one_iff.mpr ⟨o₀, ho⟩
    simp only [Finset.sum_const, Finset.card_univ, hc, one_smul]
    by_cases ht : t = t₀
    · by_cases hw : w.1 = t₀
      · simp [ht, hw, Finset.sum_ite_eq, eq_comm]
      · simp [ht, hw, Finset.sum_ite_eq, Finset.sum_ite_eq']
        intro h
        exact absurd h.symm hw
    · simp [ht]
  -- the associator
  unfold legTail
  rw [K.rd_comp (K.act_assoc_hom hW hWv hW)
    (K.act_comp (K.act_whiskerLeft hW hev) (K.act_comp hρ he)), Matrix.mul_apply, K.sum_pair]
  simp only [K.sum_tens W (Wv ⊗ W), K.sum_tens Wv W, h3, K.rd_assoc_hom hW hWv hW, K.tens_pt]
  simp only [ite_mul, one_mul, zero_mul, ite_and]
  by_cases ht : t = t₀
  · simp only [ht, ite_true]
    by_cases ht' : t₀ = t'
    · subst ht'
      by_cases hax : a = x
      · subst hax
        simp
      · simp [hax, Ne.symm hax]
    · simp [ht', Ne.symm ht']
  · simp [ht]

/-- **The trace of a left leg from a chart** (Lemma 15.17): the left leg `(χ ▷ W) α (W ◁ ev) ρ e` of a chart
`χ : H → W Wᵛ`, with the tail read as the cut at `t₀` and the coordinate pairing (`rd_legTail`), has at the point `t`
and the coordinate `b` of `H` the trace `[t = t₀] Σ_x χ_(t₀)((x, σ⁻¹ x) | b)`, the counit of `W Wᵛ` read through
the chart. -/
theorem trace_legL {H : C} (hW : K.wire W) (hWv : K.wire Wv) {χ : H ⟶ W ⊗ Wv} {ev : Wv ⊗ W ⟶ 𝟙_ C} {e : W ⟶ W}
    (hχ : K.act χ) (hev : K.act ev) (hρ : K.act (ρ_ W).hom) (he : K.act e) (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt)
    (hP : ∀ (t t' : K.Pt) (x x' : K.ι W), ∑ z, ∑ s, star (K.pass W (z, s) (t, x)) * K.pass W (z, s) (t', x') =
      if t = t' ∧ x = x' then 1 else 0) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hρr : ∀ u w, K.rd (ρ_ W).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens W (𝟙_ C) w.2).1 then 1 else 0)
    (her : ∀ u w, K.rd e u w = if u.1 = t₀ ∧ w.1 = t₀ ∧ u.2 = w.2 then 1 else 0) (t : K.Pt) (b : K.ι H) :
    ∑ x, K.rd ((χ ▷ W) ≫ legTail ev e) (t, x) (t, K.pt H W b x) =
      if t = t₀ then ∑ x, K.rd χ (t₀, K.pt W Wv x (σ.symm x)) (t₀, b) else 0 := by
  have hT : K.act (legTail ev e) :=
    K.act_comp (K.act_assoc_hom hW hWv hW) (K.act_comp (K.act_whiskerLeft hW hev) (K.act_comp hρ he))
  have h4 : ∀ x, K.rd ((χ ▷ W) ≫ legTail ev e) (t, x) (t, K.pt H W b x) =
      if t = t₀ then K.rd χ (t₀, K.pt W Wv x (σ.symm x)) (t₀, b) else 0 := by
    intro x
    rw [K.rd_comp (K.act_whiskerRight hW hχ) hT, Matrix.mul_apply, K.sum_pair]
    simp only [K.sum_tens (W ⊗ Wv) W, K.sum_tens W Wv, K.rd_legTail hW hWv hev hρ he σ t₀ hP o₀ ho hevr hρr her,
      K.rd_whiskerRight hW hχ, K.tens_pt]
    simp only [ite_mul, one_mul, zero_mul, ite_and, mul_ite, mul_one, mul_zero]
    by_cases ht : t = t₀
    · subst ht
      simp [Finset.sum_ite_eq', ← Equiv.eq_symm_apply]
    · simp [ht]
  rw [Finset.sum_congr rfl fun x _ => h4 x]
  by_cases ht : t = t₀
  · simp [ht]
  · simp [ht]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
