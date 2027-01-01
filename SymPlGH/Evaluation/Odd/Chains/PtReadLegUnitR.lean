module

public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead

/-!
# The unit law of the right leg of a chart (Lemma 15.17)

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut), Lemma 15.17 (the unit of a letter
acting through the leg), Lemma 15.16 (the chart carries the unit to the cut coevaluation).

The right leg `(Wᵛ ◁ χ) α⁻¹ (ev ▷ Wᵛ) λ e` of a chart `χ : H → W Wᵛ` contracts `Wᵛ W` by an evaluation `ev` read as the
coordinate pairing and cuts by a map `e` read as the cut of the points reached past `Wᵛ` at `t₀`,
`e_t(y | y') = Q_t(y, y') = Σ_z conj pass((z, t₀), (t, y)) pass((z, t₀), (t, y'))`. When the chart carries the vector
`η` of `H` at `t₀` to `c` times the coordinate pairing and to zero at the other points, the cut right leg has the unit
law `Σ_a η(a) R_(t, a) = c Q_t³` (`sum_smul_cutRAct_legR`), and `c Q_t` when `Q_t` is idempotent
(`sum_smul_cutRAct_legR_of_idem`).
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

/-- **The cut of the points reached past a word at `t₀`**:
`Q_t(y', y) = Σ_z conj pass((z, t₀), (t, y')) pass((z, t₀), (t, y))`. -/
def passCut (X : C) (t₀ t : K.Pt) : Matrix (K.ι X) (K.ι X) ℂ :=
  fun y' y => ∑ z, star (K.pass X (z, t₀) (t, y')) * K.pass X (z, t₀) (t, y)

/-- **The tail of a right leg reads as the coordinate pairing**: `α⁻¹ (ev ▷ Wᵛ) λ` at `(t, y' | t', y₁, x, z)` is
`δ_(t t') δ(σ y₁, x) δ(z, y')`. -/
theorem rd_legTailR (hW : K.wire W) (hWv : K.wire Wv) {ev : Wv ⊗ W ⟶ 𝟙_ C} (hev : K.act ev)
    (hlu : K.act (λ_ Wv).hom) (σ : K.ι Wv ≃ K.ι W) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hlr : ∀ u w, K.rd (λ_ Wv).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens (𝟙_ C) Wv w.2).2 then 1 else 0)
    (t t' : K.Pt) (y' y₁ : K.ι Wv) (x : K.ι W) (z : K.ι Wv) :
    K.rd ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y') (t', K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) =
      if t = t' ∧ σ y₁ = x ∧ z = y' then 1 else 0 := by
  have hc : Fintype.card (K.ι (𝟙_ C)) = 1 := Fintype.card_eq_one_iff.mpr ⟨o₀, ho⟩
  rw [K.rd_comp (K.act_assoc_inv hWv hW hWv) (K.act_comp (K.act_whiskerRight hWv hev) hlu),
    K.rd_comp (K.act_whiskerRight hWv hev) hlu]
  simp only [Matrix.mul_apply, K.sum_pair, K.sum_tens, K.rd_whiskerRight hWv hev, hevr, hlr,
    K.rd_assoc_inv hWv hW hWv, K.tens_pt, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ptSum_ite_irrel]
  simp only [Finset.sum_const, Finset.card_univ, hc, one_smul]
  by_cases h1 : t = t'
  · subst h1
    by_cases h2 : σ y₁ = x
    · by_cases h3 : z = y'
      · subst h3
        simp [h2]
      · simp [h2, h3, Ne.symm h3]
    · simp [h2]
  · simp [h1]

/-- **The unit law of the right leg of a chart** (Lemmas 15.17 and 15.16): when the chart carries `η` at `t₀` to `c`
times the coordinate pairing and to zero at the other points, and the cut reads as `Q`, the cut right leg has
`Σ_a η(a) R_(t, a) = c Q_t³`. -/
theorem sum_smul_cutRAct_legR {H : C} (hW : K.wire W) (hWv : K.wire Wv) {χ : H ⟶ W ⊗ Wv} {ev : Wv ⊗ W ⟶ 𝟙_ C}
    {e : Wv ⟶ Wv} (hχ : K.act χ) (hev : K.act ev) (hlu : K.act (λ_ Wv).hom) (he : K.act e) (σ : K.ι Wv ≃ K.ι W)
    (t₀ : K.Pt) (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hlr : ∀ u w, K.rd (λ_ Wv).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens (𝟙_ C) Wv w.2).2 then 1 else 0)
    (her : ∀ t y y', K.rd e (t, y) (t, y') = K.passCut Wv t₀ t y y') (η : K.ι H → ℂ) (c : ℂ)
    (hχu : ∀ x' z, ∑ b, η b * K.rd χ (t₀, K.pt W Wv x' z) (t₀, b) = if σ z = x' then c else 0)
    (hχ0 : ∀ s, s ≠ t₀ → ∀ w, ∑ b, η b * K.rd χ (s, w) (s, b) = 0) (t : K.Pt) :
    ∑ a, η a • K.cutRAct ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t₀ (t, a) =
      c • (K.passCut Wv t₀ t * (K.passCut Wv t₀ t * K.passCut Wv t₀ t)) := by
  -- the chart summed against `η` at every point
  have hG : ∀ s x z, ∑ b, η b * K.rd χ (s, K.pt W Wv x z) (s, b) =
      if s = t₀ then (if σ z = x then c else 0) else 0 := fun s x z => by
    by_cases hs : s = t₀
    · subst hs
      rw [ite_eq_left rfl, hχu]
    · rw [ite_eq_right hs, hχ0 s hs]
  have aT : K.act ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) :=
    K.act_comp (K.act_assoc_inv hWv hW hWv) (K.act_comp (K.act_whiskerRight hWv hev) hlu)
  have aL : K.act (Wv ◁ χ) := K.act_whiskerLeft hWv hχ
  -- the chart beside `Wᵛ`, summed against `η`
  have hB : ∀ y₁ x z y, ∑ a, η a * K.rd (Wv ◁ χ) (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) (t, K.pt Wv H y a) =
      (if σ z = x then c else 0) * K.passCut Wv t₀ t y₁ y := fun y₁ x z y => by
    simp only [K.rd_whiskerLeft hWv hχ, K.tens_pt]
    have e1 : ∀ a z' s, ∑ s', star (K.pass Wv (z', s) (t, y₁)) * K.rd χ (s, K.pt W Wv x z) (s', a) *
        K.pass Wv (z', s') (t, y) =
        star (K.pass Wv (z', s) (t, y₁)) * K.rd χ (s, K.pt W Wv x z) (s, a) * K.pass Wv (z', s) (t, y) :=
      fun a z' s => Finset.sum_eq_single s (fun s' _ h => by rw [K.rd_diag hχ _ _ (Ne.symm h)]; ring) (by simp)
    simp only [e1]
    calc ∑ a, η a * ∑ z', ∑ s, star (K.pass Wv (z', s) (t, y₁)) * K.rd χ (s, K.pt W Wv x z) (s, a) *
          K.pass Wv (z', s) (t, y)
        = ∑ z', ∑ s, star (K.pass Wv (z', s) (t, y₁)) *
            (∑ a, η a * K.rd χ (s, K.pt W Wv x z) (s, a)) * K.pass Wv (z', s) (t, y) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
          simp only [hG, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          unfold passCut
          split_ifs
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z' _ => by ring
          · simp
  -- the chart and the tail, summed against `η`
  have hN : ∀ y₄ y, ∑ a, η a * K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄)
      (t, K.pt Wv H y a) = c * K.passCut Wv t₀ t y₄ y := fun y₄ y => by
    have e2 : ∀ a, K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a) =
        ∑ y₁, ∑ x, ∑ z, K.rd ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄)
          (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) *
          K.rd (Wv ◁ χ) (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) (t, K.pt Wv H y a) := fun a => by
      rw [K.rd_comp aL aT, Matrix.mul_apply, K.sum_pair]
      rw [Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun w _ => by
        rw [K.rd_diag aT _ _ (Ne.symm hs), zero_mul]) (by simp)]
      rw [K.sum_tens]
      exact Finset.sum_congr rfl fun y₁ _ => K.sum_tens W Wv _
    have hcol : ∀ a, ∑ y₁, ∑ x, ∑ z, (if σ y₁ = x ∧ z = y₄ then
        K.rd (Wv ◁ χ) (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv x z)) (t, K.pt Wv H y a) else 0) =
        ∑ y₁, K.rd (Wv ◁ χ) (t, K.pt Wv (W ⊗ Wv) y₁ (K.pt W Wv (σ y₁) y₄)) (t, K.pt Wv H y a) := fun a =>
      Finset.sum_congr rfl fun y₁ _ => by
        simp only [ite_and, ptSum_ite_irrel, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [e2, K.rd_legTailR hW hWv hev hlu σ o₀ ho hevr hlr, true_and, ite_mul, one_mul, zero_mul, hcol,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun y₁ _ => hB y₁ (σ y₁) y₄ y]
    simp only [σ.injective.eq_iff, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- the cut after the tail
  have hr : ∀ y₃ y a, K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) (t, y₃) (t, K.pt Wv H y a) =
      ∑ y₄, K.passCut Wv t₀ t y₃ y₄ *
        K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a) := by
    intro y₃ y a
    have eq : (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e =
        ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ≫ e := by simp only [Category.assoc]
    rw [eq, K.rd_comp (K.act_comp aL aT) he, Matrix.mul_apply, K.sum_pair]
    rw [Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun w _ => by
      rw [K.rd_diag he _ _ (Ne.symm hs), zero_mul]) (by simp)]
    exact Finset.sum_congr rfl fun y₄ _ => by rw [her]
  have hcut : ∀ a, K.cutRAct ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t₀ (t, a) =
      K.passCut Wv t₀ t * (K.passCut Wv t₀ t * Matrix.of fun y₄ y =>
        K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a)) := by
    intro a
    have h1 : (Matrix.of fun y₃ y =>
        K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) (t, y₃) (t, K.pt Wv H y a)) =
        K.passCut Wv t₀ t * Matrix.of fun y₄ y =>
          K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a) := by
      ext y₃ y
      rw [Matrix.of_apply, hr, Matrix.mul_apply]
      rfl
    rw [← h1]
    ext y' y
    simp only [cutRAct, passCut, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  have hM : ∑ a, η a • (Matrix.of fun y₄ y =>
      K.rd ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) (t, y₄) (t, K.pt Wv H y a)) =
      c • K.passCut Wv t₀ t := by
    ext y₄ y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact hN y₄ y
  simp only [hcut, ← Matrix.mul_smul, ← Matrix.mul_sum, hM]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
