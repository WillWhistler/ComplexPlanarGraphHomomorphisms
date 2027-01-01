module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnit

/-!
# The adjoint law of a left leg from a chart (Lemma 15.17)

See Lemma 15.17 (`S` is a `*`-representation: the adjoint of an action inserts the trace-dual
basis; the reader bends).

The left leg `(χ ▷ W) α (W ◁ ev) ρ e` of a chart `χ : H → W Wᵛ` has the entries `[t = t₀] χ_(t₀)((x', σ⁻¹ x) | b)`
(`rd_legL`). So a chart whose entries at `t₀` are conjugated by exchanging the two coordinates through `σ` and
recombining the coordinates of `H` by `c` gives the left leg the adjoint law `L_bᴴ = Σ_b' c(b, b') L_b'`
(`cutLAct_legL_adjoint`).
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

/-- **The adjoint law of a left leg from a chart** (Lemma 15.17): when the chart read at `t₀` satisfies
`conj χ((x, σ⁻¹ x') | b) = Σ_b' c(b, b') χ((x', σ⁻¹ x) | b')`, the left leg at `t₀` satisfies
`L_bᴴ = Σ_b' c(b, b') L_b'`. -/
theorem cutLAct_legL_adjoint {H : C} (hW : K.wire W) (hWv : K.wire Wv) {χ : H ⟶ W ⊗ Wv} {ev : Wv ⊗ W ⟶ 𝟙_ C}
    {e : W ⟶ W} (hχ : K.act χ) (hev : K.act ev) (hρ : K.act (ρ_ W).hom) (he : K.act e) (σ : K.ι Wv ≃ K.ι W)
    (t₀ : K.Pt)
    (hP : ∀ (t t' : K.Pt) (x x' : K.ι W), ∑ z, ∑ s, star (K.pass W (z, s) (t, x)) * K.pass W (z, s) (t', x') =
      if t = t' ∧ x = x' then 1 else 0) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hρr : ∀ u w, K.rd (ρ_ W).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens W (𝟙_ C) w.2).1 then 1 else 0)
    (her : ∀ u w, K.rd e u w = if u.1 = t₀ ∧ w.1 = t₀ ∧ u.2 = w.2 then 1 else 0) (c : K.ι H → K.ι H → ℂ)
    (hχd : ∀ x x' b, star (K.rd χ (t₀, K.pt W Wv x (σ.symm x')) (t₀, b)) =
      ∑ b', c b b' * K.rd χ (t₀, K.pt W Wv x' (σ.symm x)) (t₀, b')) (b : K.ι H) :
    (K.cutLAct ((χ ▷ W) ≫ legTail ev e) t₀ b)ᴴ = ∑ b', c b b' • K.cutLAct ((χ ▷ W) ≫ legTail ev e) t₀ b' := by
  ext x' x
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cutLAct,
    K.rd_legL hW hWv hχ hev hρ he σ t₀ hP o₀ ho hevr hρr her, ite_true]
  exact hχd x x' b

end PtRead

end SymPlGH.Evaluation.Odd.Chains
