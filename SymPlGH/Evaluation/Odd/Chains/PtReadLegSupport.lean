module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnitR

/-!
# The right leg of a chart read at one point only (Lemma 15.17)

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut, the chart landing in the pad of
the cut), Lemma 15.16.

The right leg `(Wᵛ ◁ χ) α⁻¹ (ev ▷ Wᵛ) λ e` of a chart `χ : H → W Wᵛ` read as zero at every point but `t₀`, with `ev`
read as the coordinate pairing and `e` as the cut `Q_t` of the points reached past `Wᵛ` at `t₀`, is cut to `t₀` as
`R_(t, a) = Q_t Q_t X_a Q_t` (`cutRAct_legR_of_support`), `X_a(y, y₁) = χ_(t₀)(σ y₁, y | a)` the chart at `t₀` with
its first letter turned by `σ`, the same at every point `t`.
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

/-- **The chart at `t₀` with its first letter turned**: `X_a(y, y₁) = χ_(t₀)(σ y₁, y | a)`. -/
def chartAt {H : C} (χ : H ⟶ W ⊗ Wv) (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt) (a : K.ι H) : Matrix (K.ι Wv) (K.ι Wv) ℂ :=
  fun y y₁ => K.rd χ (t₀, K.pt W Wv (σ y₁) y) (t₀, a)

/-- **The cut right leg of a chart read at one point** (Lemma 15.17): `R_(t, a) = Q_t Q_t X_a Q_t`. -/
theorem cutRAct_legR_of_support {H : C} (hW : K.wire W) (hWv : K.wire Wv) {χ : H ⟶ W ⊗ Wv} {ev : Wv ⊗ W ⟶ 𝟙_ C}
    {e : Wv ⟶ Wv} (hχ : K.act χ) (hev : K.act ev) (hlu : K.act (λ_ Wv).hom) (he : K.act e) (σ : K.ι Wv ≃ K.ι W)
    (t₀ : K.Pt) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hlr : ∀ u w, K.rd (λ_ Wv).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens (𝟙_ C) Wv w.2).2 then 1 else 0)
    (her : ∀ t y y', K.rd e (t, y) (t, y') = K.passCut Wv t₀ t y y')
    (hχs : ∀ s, s ≠ t₀ → ∀ w b, K.rd χ (s, w) (s, b) = 0) (t : K.Pt) (a : K.ι H) :
    K.cutRAct ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t₀ (t, a) =
      K.passCut Wv t₀ t * (K.passCut Wv t₀ t * (K.chartAt χ σ t₀ a * K.passCut Wv t₀ t)) := by
  have aT : K.act ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) :=
    K.act_comp (K.act_assoc_inv hWv hW hWv) (K.act_comp (K.act_whiskerRight hWv hev) hlu)
  have aL : K.act (Wv ◁ χ) := K.act_whiskerLeft hWv hχ
  -- the chart beside `Wᵛ`
  have hB : ∀ y₁ x z y, K.rd (Wv ◁ χ) (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) (t, K.pt Wv H y a) =
      K.passCut Wv t₀ t y₁ y * K.rd χ (t₀, K.pt W Wv x z) (t₀, a) := fun y₁ x z y => by
    simp only [K.rd_whiskerLeft hWv hχ, K.tens_pt]
    have e1 : ∀ z' s, ∑ s', star (K.pass Wv (z', s) (t, y₁)) * K.rd χ (s, K.pt W Wv x z) (s', a) *
        K.pass Wv (z', s') (t, y) =
        star (K.pass Wv (z', s) (t, y₁)) * K.rd χ (s, K.pt W Wv x z) (s, a) * K.pass Wv (z', s) (t, y) :=
      fun z' s => Finset.sum_eq_single s (fun s' _ h => by rw [K.rd_diag hχ _ _ (Ne.symm h)]; ring) (by simp)
    simp only [e1]
    have e2 : ∀ z', ∑ s, star (K.pass Wv (z', s) (t, y₁)) * K.rd χ (s, K.pt W Wv x z) (s, a) *
        K.pass Wv (z', s) (t, y) =
        star (K.pass Wv (z', t₀) (t, y₁)) * K.rd χ (t₀, K.pt W Wv x z) (t₀, a) * K.pass Wv (z', t₀) (t, y) :=
      fun z' => Finset.sum_eq_single t₀ (fun s _ hs => by rw [hχs s hs]; ring) (by simp)
    simp only [e2, passCut, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z' _ => by ring
  -- the chart and the tail
  have hN : ∀ y₄ y, K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a) =
      (K.chartAt χ σ t₀ a * K.passCut Wv t₀ t) y₄ y := fun y₄ y => by
    have e2 : K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a) =
        ∑ y₁, ∑ x, ∑ z, K.rd ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄)
          (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) *
          K.rd (Wv ◁ χ) (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) (t, K.pt Wv H y a) := by
      rw [K.rd_comp aL aT, Matrix.mul_apply, K.sum_pair]
      rw [Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun w _ => by
        rw [K.rd_diag aT _ _ (Ne.symm hs), zero_mul]) (by simp)]
      rw [K.sum_tens]
      exact Finset.sum_congr rfl fun y₁ _ => K.sum_tens W Wv _
    rw [e2]
    simp only [K.rd_legTailR hW hWv hev hlu σ o₀ ho hevr hlr, true_and, ite_mul, one_mul, zero_mul, hB, ite_and,
      ptSum_ite_irrel, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mul_apply, chartAt]
    exact Finset.sum_congr rfl fun y₁ _ => by ring
  -- the cut after the tail
  have hr : ∀ y₃ y, K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) (t, y₃) (t, K.pt Wv H y a) =
      ∑ y₄, K.passCut Wv t₀ t y₃ y₄ *
        K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a) := by
    intro y₃ y
    have eq : (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e =
        ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ≫ e := by simp only [Category.assoc]
    rw [eq, K.rd_comp (K.act_comp aL aT) he, Matrix.mul_apply, K.sum_pair]
    rw [Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun w _ => by
      rw [K.rd_diag he _ _ (Ne.symm hs), zero_mul]) (by simp)]
    exact Finset.sum_congr rfl fun y₄ _ => by rw [her]
  have h1 : (Matrix.of fun y₃ y =>
      K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) (t, y₃) (t, K.pt Wv H y a)) =
      K.passCut Wv t₀ t * (K.chartAt χ σ t₀ a * K.passCut Wv t₀ t) := by
    ext y₃ y
    rw [Matrix.of_apply, hr, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y₄ _ => by rw [hN]
  rw [← h1]
  ext y' y
  simp only [cutRAct, passCut, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
