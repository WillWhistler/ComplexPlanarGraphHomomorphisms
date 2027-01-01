module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLoopClosure

/-!
# The `*`-law of a chart read at a point (Lemma 15.17)

See Lemma 15.17 (`S` is a `*`-representation; the chart read at the copied point pair).

Through a reading at the points of a reference (`PtRead`), let `χ : H → A` be a chart into a wire word `A` with
adjoint `χ'` (`rd χ' = (rd χ)ᴴ`), and let the map-level `*`-law `Ω (A ◁ χ') = Ω₀ (χ ▷ H)` hold for a cup `Ω` of `A`
reading at `t₀` as `σ` times the exchange `sw` of the coordinates, and a cup `Ω₀` of `H`. If `χ` vanishes off the
point `t₀`, the exchanged conjugate columns of `χ` at `t₀` pass `A` literally at `t₀`, and the right side reads at `t₀`
as `χ` followed by coefficients `ĉ`, then `σ conj χ(sw X | b) = Σ_h χ(X | h) ĉ(h, b)` (`rd_chart_star_of_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace PtRead

variable (K : PtRead C)

/-- **The `*`-law of a chart read at a point** (Lemma 15.17). -/
theorem rd_chart_star_of_cup {A H : C} (hA : K.wire A) {χ : H ⟶ A} {χ' : A ⟶ H} (hχ' : K.act χ')
    (hadj : ∀ u w, K.rd χ' u w = star (K.rd χ w u)) {Ω : 𝟙_ C ⟶ A ⊗ A} (hΩ : K.act Ω)
    {Ω₀ : 𝟙_ C ⟶ H ⊗ H} (hid : Ω ≫ (A ◁ χ') = Ω₀ ≫ (χ ▷ H)) (t₀ : K.Pt) (o : K.ι (𝟙_ C)) (σ : ℂ)
    (sw : K.ι A → K.ι A)
    (hrd : ∀ Y Y₂, K.rd Ω (t₀, K.pt A A Y Y₂) (t₀, o) = if Y₂ = sw Y then σ else 0)
    (hoff : ∀ s, s ≠ t₀ → ∀ y h, K.rd χ (s, y) (s, h) = 0)
    (hlit : ∀ (X : K.ι A) (b : K.ι H), ∑ Y, ∑ z, star (K.pass A (z, t₀) (t₀, X)) *
        star (K.rd χ (t₀, sw Y) (t₀, b)) * K.pass A (z, t₀) (t₀, Y) = star (K.rd χ (t₀, sw X) (t₀, b)))
    (ĉ : K.ι H → K.ι H → ℂ)
    (hR : ∀ X b, K.rd (Ω₀ ≫ (χ ▷ H)) (t₀, K.pt A H X b) (t₀, o) = ∑ h, K.rd χ (t₀, X) (t₀, h) * ĉ h b)
    (X : K.ι A) (b : K.ι H) :
    σ * star (K.rd χ (t₀, sw X) (t₀, b)) = ∑ h, K.rd χ (t₀, X) (t₀, h) * ĉ h b := by
  rw [← hR X b, ← hid, K.rd_comp hΩ (K.act_whiskerLeft hA hχ'), Matrix.mul_apply, K.sum_pair,
    Finset.sum_eq_single t₀ (fun p _ hp => Finset.sum_eq_zero fun v _ => by
      rw [K.rd_diag hΩ (p, v) (t₀, o) hp, mul_zero]) (by simp), K.sum_tens A A]
  have e1 : ∀ Y Y₂, K.rd (A ◁ χ') (t₀, K.pt A H X b) (t₀, K.pt A A Y Y₂) * K.rd Ω (t₀, K.pt A A Y Y₂) (t₀, o) =
      if Y₂ = sw Y then σ * ∑ z, star (K.pass A (z, t₀) (t₀, X)) * star (K.rd χ (t₀, sw Y) (t₀, b)) *
        K.pass A (z, t₀) (t₀, Y) else 0 := fun Y Y₂ => by
    rw [hrd]
    split_ifs with hY
    · subst hY
      rw [K.rd_whiskerLeft hA hχ']
      simp only [K.tens_pt]
      rw [mul_comm _ σ]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun s' _ => by
        by_cases hss : s = s'
        · subst hss; rw [hadj, hoff s hs, star_zero]; ring
        · rw [K.rd_diag hχ' (s, b) (s', sw Y) hss]; ring) (by simp),
        Finset.sum_eq_single t₀ (fun s' _ hs' => by rw [K.rd_diag hχ' (t₀, b) (s', sw Y) (Ne.symm hs')]; ring)
          (by simp), hadj]
    · rw [mul_zero]
  simp only [e1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, hlit X b]
/-- **The inner bend of a nested cup read at a point**: `λ⁻¹ (cup ▷ Wᵛ) α` at `(s, a₂ a₃ a₄ | s, a)` is
`δ(a₂, e a₃) δ(a₄, a)`. -/
theorem rd_innerBend {W Wv : C} (hW : K.wire W) (hWv : K.wire Wv) {cup : 𝟙_ C ⟶ Wv ⊗ W} (hcup : K.act cup)
    (hlu : K.act (λ_ Wv).inv) (o : K.ι (𝟙_ C)) (ho : ∀ o', o' = o) (e : K.ι W ≃ K.ι Wv)
    (hrc : ∀ s a' a, K.rd cup (s, K.pt Wv W a' a) (s, o) = if a' = e a then 1 else 0)
    (hrl : ∀ s x y, K.rd (λ_ Wv).inv (s, K.pt (𝟙_ C) Wv o x) (s, y) = if x = y then 1 else 0)
    (s : K.Pt) (a₂ : K.ι Wv) (a₃ : K.ι W) (a₄ a : K.ι Wv) :
    K.rd ((λ_ Wv).inv ≫ (cup ▷ Wv) ≫ (α_ Wv W Wv).hom) (s, K.pt Wv (W ⊗ Wv) a₂ (K.pt W Wv a₃ a₄)) (s, a) =
      if a₂ = e a₃ ∧ a₄ = a then 1 else 0 := by
  have a1 := K.act_whiskerRight hWv hcup
  have a2 := K.act_assoc_hom hWv hW hWv
  have e1 : ∀ c, K.rd ((cup ▷ Wv) ≫ (α_ Wv W Wv).hom) (s, K.pt Wv (W ⊗ Wv) a₂ (K.pt W Wv a₃ a₄))
      (s, K.pt (𝟙_ C) Wv o c) = if a₂ = e a₃ ∧ a₄ = c then 1 else 0 := fun c => by
    rw [K.rd_comp_pt a1 a2, K.sum_tens (Wv ⊗ W) Wv, Finset.sum_eq_single (K.pt Wv W a₂ a₃)
      (fun p _ hp => Finset.sum_eq_zero fun c' _ => by
        rw [K.rd_assoc_hom hWv hW hWv]
        simp only [K.tens_pt]
        have hn : ¬ (s = s ∧ a₂ = (K.tens Wv W p).1 ∧ a₃ = (K.tens Wv W p).2 ∧ a₄ = c') := fun h => hp (by
          rw [show p = K.pt Wv W (K.tens Wv W p).1 (K.tens Wv W p).2 by simp [pt], ← h.2.1, ← h.2.2.1])
        split_ifs with h
        · exact absurd (by simpa using h) hn
        · ring) (by simp)]
    rw [Finset.sum_eq_single a₄ (fun c' _ hc' => by
        rw [K.rd_assoc_hom hWv hW hWv]
        simp only [K.tens_pt]
        have hn : ¬ (s = s ∧ a₂ = a₂ ∧ a₃ = a₃ ∧ a₄ = c') := fun h => hc' h.2.2.2.symm
        split_ifs with h
        · exact absurd (by simpa using h) hn
        · ring) (by simp)]
    rw [K.rd_assoc_hom hWv hW hWv, K.rd_whiskerRight hWv hcup]
    simp only [K.tens_pt, hrc]
    by_cases h1 : a₂ = e a₃ <;> by_cases h2 : a₄ = c <;> simp [h1, h2]
  rw [K.rd_comp_pt hlu (K.act_comp a1 a2), K.sum_tens (𝟙_ C) Wv,
    Finset.sum_eq_single o (fun o' _ ho' => absurd (ho o') ho') (by simp)]
  simp only [e1, hrl, mul_ite, ite_mul, one_mul, mul_one, mul_zero, zero_mul]
  by_cases h1 : a₂ = e a₃ <;> by_cases h2 : a₄ = a <;> simp [h1, h2]

/-- **A map read the same at every point, beside a word passed unitarily.** -/
theorem rd_whiskerLeft_pinConst {N X Z : C} (hN : K.wire N) {f : X ⟶ Z} (hf : K.act f) (c : K.ι Z) (b : K.ι X)
    (v : ℂ) (hv : ∀ s, K.rd f (s, c) (s, b) = v) (hpN : (K.pass N)ᴴ * K.pass N = 1) (t t' : K.Pt) (a a' : K.ι N) :
    K.rd (N ◁ f) (t, K.pt N Z a c) (t', K.pt N X a' b) = if t = t' ∧ a = a' then v else 0 := by
  rw [K.rd_whiskerLeft hN hf]
  simp only [K.tens_pt]
  have e : ∀ z s, ∑ s', star (K.pass N (z, s) (t, a)) * K.rd f (s, c) (s', b) * K.pass N (z, s') (t', a') =
      star (K.pass N (z, s) (t, a)) * v * K.pass N (z, s) (t', a') := fun z s => by
    rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [K.rd_diag hf _ _ (Ne.symm hs')]; ring) (by simp), hv s]
  simp only [e]
  have h := congrFun (congrFun hpN (t, a)) (t', a')
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
  simp only [Matrix.conjTranspose_apply] at h
  have e2 : ∑ z, ∑ s, star (K.pass N (z, s) (t, a)) * v * K.pass N (z, s) (t', a') =
      v * ∑ z, ∑ s, star (K.pass N (z, s) (t, a)) * K.pass N (z, s) (t', a') := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e2, h]
  by_cases h1 : t = t' <;> by_cases h2 : a = a' <;> simp [h1, h2]

/-- **A nested cup read at a point**: `coev (W ◁ λ⁻¹ (cup ▷ Wᵛ) α) α⁻¹` at `(t, a₁ a₂ a₃ a₄ | t)` is
`δ(a₂, e a₃) δ(a₄, e a₁)` when the cups read as the identification `e` and the points pass `W` unitarily. -/
theorem rd_nestCup {W Wv : C} (hW : K.wire W) (hWv : K.wire Wv) {coev : 𝟙_ C ⟶ W ⊗ Wv} {cup : 𝟙_ C ⟶ Wv ⊗ W}
    (hcoev : K.act coev) (hcup : K.act cup) (hlu : K.act (λ_ Wv).inv) (o : K.ι (𝟙_ C)) (ho : ∀ o', o' = o)
    (e : K.ι W ≃ K.ι Wv)
    (hre : ∀ s a a', K.rd coev (s, K.pt W Wv a a') (s, o) = if e a = a' then 1 else 0)
    (hrc : ∀ s a' a, K.rd cup (s, K.pt Wv W a' a) (s, o) = if a' = e a then 1 else 0)
    (hrl : ∀ s x y, K.rd (λ_ Wv).inv (s, K.pt (𝟙_ C) Wv o x) (s, y) = if x = y then 1 else 0)
    (hpW : (K.pass W)ᴴ * K.pass W = 1) (t : K.Pt) (a₁ : K.ι W) (a₂ : K.ι Wv) (a₃ : K.ι W) (a₄ : K.ι Wv) :
    K.rd (coev ≫ (W ◁ ((λ_ Wv).inv ≫ (cup ▷ Wv) ≫ (α_ Wv W Wv).hom)) ≫ (α_ W Wv (W ⊗ Wv)).inv)
      (t, K.pt (W ⊗ Wv) (W ⊗ Wv) (K.pt W Wv a₁ a₂) (K.pt W Wv a₃ a₄)) (t, o) =
      if a₂ = e a₃ ∧ a₄ = e a₁ then 1 else 0 := by
  have hM := K.act_comp hlu (K.act_comp (K.act_whiskerRight hWv hcup) (K.act_assoc_hom hWv hW hWv))
  have hN := K.act_whiskerLeft hW hM
  have hA := K.act_assoc_inv hW hWv (K.wire_tensor hW hWv)
  have eWM : ∀ b₁ b₂, K.rd (W ◁ ((λ_ Wv).inv ≫ (cup ▷ Wv) ≫ (α_ Wv W Wv).hom))
      (t, K.pt W (Wv ⊗ (W ⊗ Wv)) a₁ (K.pt Wv (W ⊗ Wv) a₂ (K.pt W Wv a₃ a₄))) (t, K.pt W Wv b₁ b₂) =
      if a₁ = b₁ ∧ a₂ = e a₃ ∧ a₄ = b₂ then 1 else 0 := fun b₁ b₂ => by
    rw [K.rd_whiskerLeft_pinConst hW hM _ _ _ (fun s => K.rd_innerBend hW hWv hcup hlu o ho e hrc hrl s a₂ a₃ a₄ b₂)
      hpW t t a₁ b₁]
    by_cases h1 : a₁ = b₁ <;> simp [h1]
  have eN : ∀ b₁ b₂, K.rd ((W ◁ ((λ_ Wv).inv ≫ (cup ▷ Wv) ≫ (α_ Wv W Wv).hom)) ≫ (α_ W Wv (W ⊗ Wv)).inv)
      (t, K.pt (W ⊗ Wv) (W ⊗ Wv) (K.pt W Wv a₁ a₂) (K.pt W Wv a₃ a₄)) (t, K.pt W Wv b₁ b₂) =
      if a₁ = b₁ ∧ a₂ = e a₃ ∧ a₄ = b₂ then 1 else 0 := fun b₁ b₂ => by
    rw [K.rd_comp_pt hN hA, Finset.sum_eq_single (K.pt W (Wv ⊗ (W ⊗ Wv)) a₁ (K.pt Wv (W ⊗ Wv) a₂ (K.pt W Wv a₃ a₄)))
      (fun c' _ hc' => by
        rw [K.rd_assoc_inv hW hWv (K.wire_tensor hW hWv)]
        split_ifs with h
        · refine absurd ?_ hc'
          simp only [K.tens_pt] at h
          obtain ⟨-, h1, h2, h3⟩ := h
          rw [show c' = K.pt W (Wv ⊗ (W ⊗ Wv)) (K.tens W (Wv ⊗ (W ⊗ Wv)) c').1
            (K.pt Wv (W ⊗ Wv) (K.tens Wv (W ⊗ Wv) (K.tens W (Wv ⊗ (W ⊗ Wv)) c').2).1
              (K.tens Wv (W ⊗ Wv) (K.tens W (Wv ⊗ (W ⊗ Wv)) c').2).2) by simp [pt], ← h1, ← h2, ← h3]
        · rw [zero_mul])
      (by simp), K.rd_assoc_inv hW hWv (K.wire_tensor hW hWv)]
    simp only [K.tens_pt, true_and, and_self, ite_true, one_mul, eWM]
  rw [K.rd_comp_pt hcoev (K.act_comp hN hA), K.sum_tens W Wv]
  simp only [eN, hre, ite_mul, one_mul, zero_mul]
  by_cases h2 : a₂ = e a₃
  · simp only [h2, true_and]
    rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [true_and]
    rw [Finset.sum_eq_single a₄ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    by_cases h4 : a₄ = e a₁ <;> simp [h4, eq_comm]
  · simp [h2]
/-- **A map diagonal in the points beside a word, read at a point**: `N ◁ f` at `(t, a c | t, a' c')` is
`Σ_(z, s) conj pass(z, s | t, a) f_s(c | c') pass(z, s | t, a')`. -/
theorem rd_whiskerLeft_diag {N Z Z' : C} (hN : K.wire N) {f : Z ⟶ Z'} (hf : K.act f) (t : K.Pt) (a a' : K.ι N)
    (c : K.ι Z') (c' : K.ι Z) :
    K.rd (N ◁ f) (t, K.pt N Z' a c) (t, K.pt N Z a' c') =
      ∑ z, ∑ s, star (K.pass N (z, s) (t, a)) * K.rd f (s, c) (s, c') * K.pass N (z, s) (t, a') := by
  rw [K.rd_whiskerLeft hN hf]
  simp only [K.tens_pt]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_eq_single s (fun s' _ hs' => by rw [K.rd_diag hf _ _ (Ne.symm hs')]; ring) (by simp)

end PtRead

end SymPlGH.Evaluation.Odd.Chains
