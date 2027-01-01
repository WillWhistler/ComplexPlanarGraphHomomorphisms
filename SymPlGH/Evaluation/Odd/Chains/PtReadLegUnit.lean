module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegTrace

/-!
# The entries of a left leg from a chart, and its unit law (Lemma 15.17)

Lemma 15.17 (the left leg acts on `S` at the matching cut), Lemmas 15.17 and 15.16 (the chart
carries the unit to the cut coevaluation).

The left leg `(χ ▷ W) α (W ◁ ev) ρ e` of a chart `χ : H → W Wᵛ`, with its tail read as the cut at `t₀` and the
coordinate pairing (`rd_legTail`), has the entries `[t = t₀] χ_(t₀)((x', σ⁻¹ x) | b)` (`rd_legL`). So a chart carrying
a vector `η` of `H` at `t₀` to `c` times the coordinate pairing gives the left leg the unit law
`Σ_b η(b) L_b = c · 1` at `t₀` (`sum_smul_cutLAct_legL`).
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

/-- **The entries of a left leg from a chart**: `l_t(x' | b, x) = [t = t₀] χ_(t₀)((x', σ⁻¹ x) | b)`. -/
theorem rd_legL {H : C} (hW : K.wire W) (hWv : K.wire Wv) {χ : H ⟶ W ⊗ Wv} {ev : Wv ⊗ W ⟶ 𝟙_ C} {e : W ⟶ W}
    (hχ : K.act χ) (hev : K.act ev) (hρ : K.act (ρ_ W).hom) (he : K.act e) (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt)
    (hP : ∀ (t t' : K.Pt) (x x' : K.ι W), ∑ z, ∑ s, star (K.pass W (z, s) (t, x)) * K.pass W (z, s) (t', x') =
      if t = t' ∧ x = x' then 1 else 0) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hρr : ∀ u w, K.rd (ρ_ W).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens W (𝟙_ C) w.2).1 then 1 else 0)
    (her : ∀ u w, K.rd e u w = if u.1 = t₀ ∧ w.1 = t₀ ∧ u.2 = w.2 then 1 else 0) (t : K.Pt) (b : K.ι H)
    (x' x : K.ι W) :
    K.rd ((χ ▷ W) ≫ legTail ev e) (t, x') (t, K.pt H W b x) =
      if t = t₀ then K.rd χ (t₀, K.pt W Wv x' (σ.symm x)) (t₀, b) else 0 := by
  have hT : K.act (legTail ev e) :=
    K.act_comp (K.act_assoc_hom hW hWv hW) (K.act_comp (K.act_whiskerLeft hW hev) (K.act_comp hρ he))
  rw [K.rd_comp (K.act_whiskerRight hW hχ) hT, Matrix.mul_apply, K.sum_pair]
  simp only [K.sum_tens (W ⊗ Wv) W, K.sum_tens W Wv, K.rd_legTail hW hWv hev hρ he σ t₀ hP o₀ ho hevr hρr her,
    K.rd_whiskerRight hW hχ, K.tens_pt]
  simp only [ite_mul, one_mul, zero_mul, ite_and, mul_ite, mul_one, mul_zero]
  by_cases ht : t = t₀
  · subst ht
    simp [Finset.sum_ite_eq', ← Equiv.eq_symm_apply]
  · simp [ht]

/-- **The unit law of a left leg from a chart** (Lemmas 15.17 and 15.16): when the chart carries the vector `η` of `H`
at `t₀` to `c` times the coordinate pairing, `Σ_b η(b) L_b = c · 1` for the left leg at `t₀`. -/
theorem sum_smul_cutLAct_legL {H : C} (hW : K.wire W) (hWv : K.wire Wv) {χ : H ⟶ W ⊗ Wv} {ev : Wv ⊗ W ⟶ 𝟙_ C}
    {e : W ⟶ W} (hχ : K.act χ) (hev : K.act ev) (hρ : K.act (ρ_ W).hom) (he : K.act e) (σ : K.ι Wv ≃ K.ι W)
    (t₀ : K.Pt)
    (hP : ∀ (t t' : K.Pt) (x x' : K.ι W), ∑ z, ∑ s, star (K.pass W (z, s) (t, x)) * K.pass W (z, s) (t', x') =
      if t = t' ∧ x = x' then 1 else 0) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hρr : ∀ u w, K.rd (ρ_ W).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens W (𝟙_ C) w.2).1 then 1 else 0)
    (her : ∀ u w, K.rd e u w = if u.1 = t₀ ∧ w.1 = t₀ ∧ u.2 = w.2 then 1 else 0) (η : K.ι H → ℂ) (c : ℂ)
    (hχu : ∀ x' z, ∑ b, η b * K.rd χ (t₀, K.pt W Wv x' z) (t₀, b) = if σ z = x' then c else 0) :
    ∑ b, η b • K.cutLAct ((χ ▷ W) ≫ legTail ev e) t₀ b = c • (1 : Matrix (K.ι W) (K.ι W) ℂ) := by
  ext x' x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cutLAct,
    K.rd_legL hW hWv hχ hev hρ he σ t₀ hP o₀ ho hevr hρr her, ite_true, hχu, Equiv.apply_symm_apply,
    Matrix.one_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

end PtRead

end SymPlGH.Evaluation.Odd.Chains
