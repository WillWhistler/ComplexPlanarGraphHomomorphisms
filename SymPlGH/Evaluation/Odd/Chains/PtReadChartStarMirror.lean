module

public import SymPlGH.Evaluation.Odd.Chains.PtReadChartStar
public import SymPlGH.Evaluation.Odd.Chains.PtReadNestSwap
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegMulL

/-!
# The mirror `*`-law of a chart read at a point (Lemma 15.17)

See Lemma 15.17 (the cup is symmetric), Lemma 15.17.

Through a reading at the points of a reference (`PtRead`), let `χ : H → A` be a chart between wire words, vanishing
off the point `t₀`, with adjoint `χ'` (`rd χ' = (rd χ)ᴴ`), and let the mirror map-level `*`-law
`Ω (χ' ▷ A) = Ω₀ (H ◁ χ)` hold for a cup `Ω` of `A` reading at `t₀` as `σ` times an involutive exchange `sw` of the
coordinates. Then (`rd_chart_star_of_cup_mirror`)
`σ conj χ(sw X | b) = Σ_(b₁, h) Q(b, b₁) Ω₀(b₁, h) χ(X | h)`, `Q = passCut H t₀ t₀`:
the chart on the second leg of the cup of `H` is read after the passage of `t₀` through `H`, and the left side needs
no condition on `χ` (the chart beside `A` on the right is read literally).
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

/-- **The exchange of the two letters is an involution.** -/
theorem swapPt_swapPt {W Wv : C} (e : K.ι W ≃ K.ι Wv) (Y : K.ι (W ⊗ Wv)) : K.swapPt e (K.swapPt e Y) = Y := by
  simp only [swapPt, K.tens_pt, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact (K.tens W Wv).symm_apply_apply Y

/-- Swapping the indices of `W ⊗ Wᵛ` along `e` is an involution, in the form of an equivalence of
    equations. -/
theorem swapPt_eq_iff {W Wv : C} (e : K.ι W ≃ K.ι Wv) (X Y : K.ι (W ⊗ Wv)) :
    X = K.swapPt e Y ↔ Y = K.swapPt e X :=
  ⟨fun h => by rw [h, K.swapPt_swapPt], fun h => by rw [h, K.swapPt_swapPt]⟩

/-- **The mirror `*`-law of a chart read at a point** (Lemma 15.17). -/
theorem rd_chart_star_of_cup_mirror {A H : C} (hH : K.wire H) (hA : K.wire A) {χ : H ⟶ A} {χ' : A ⟶ H}
    (hχ : K.act χ) (hχ' : K.act χ') (hadj : ∀ u w, K.rd χ' u w = star (K.rd χ w u)) {Ω : 𝟙_ C ⟶ A ⊗ A}
    (hΩ : K.act Ω) {Ω₀ : 𝟙_ C ⟶ H ⊗ H} (hΩ₀ : K.act Ω₀) (hid : Ω ≫ (χ' ▷ A) = Ω₀ ≫ (H ◁ χ)) (t₀ : K.Pt)
    (o : K.ι (𝟙_ C)) (σ : ℂ) (sw : K.ι A → K.ι A) (hsw : ∀ X Y, X = sw Y ↔ Y = sw X)
    (hrd : ∀ Y Y₂, K.rd Ω (t₀, K.pt A A Y Y₂) (t₀, o) = if Y₂ = sw Y then σ else 0)
    (hoff : ∀ s, s ≠ t₀ → ∀ y h, K.rd χ (s, y) (s, h) = 0) (b : K.ι H) (X : K.ι A) :
    σ * star (K.rd χ (t₀, sw X) (t₀, b)) =
      ∑ b₁, ∑ h, K.passCut H t₀ t₀ b b₁ * K.rd Ω₀ (t₀, K.pt H H b₁ h) (t₀, o) * K.rd χ (t₀, X) (t₀, h) := by
  have hL : K.rd (Ω ≫ (χ' ▷ A)) (t₀, K.pt H A b X) (t₀, o) = σ * star (K.rd χ (t₀, sw X) (t₀, b)) := by
    rw [K.rd_comp_pt hΩ (K.act_whiskerRight hA hχ'), K.sum_tens A A]
    have e : ∀ Y Y₂, K.rd (χ' ▷ A) (t₀, K.pt H A b X) (t₀, K.pt A A Y Y₂) * K.rd Ω (t₀, K.pt A A Y Y₂) (t₀, o) =
        if Y = sw X then (if Y₂ = X then σ * star (K.rd χ (t₀, Y) (t₀, b)) else 0) else 0 := by
      intro Y Y₂
      rw [K.rd_whiskerRight hA hχ', hrd]
      simp only [K.tens_pt, hadj]
      by_cases h1 : Y₂ = X
      · subst h1
        by_cases h2 : Y = sw Y₂
        · have h3 : Y₂ = sw Y := (hsw Y₂ Y).2 h2
          rw [ite_eq_left h3, ite_eq_left h2]
          simp only [eq_self_iff_true, ite_true, mul_one, ite_true]
          ring
        · have h3 : ¬ Y₂ = sw Y := fun h => h2 ((hsw Y₂ Y).1 h)
          simp [h2, h3]
      · simp [h1, Ne.symm h1]
    simp only [e]
    rw [Finset.sum_eq_single (sw X) (fun Y _ hY => by simp [hY]) (by simp)]
    simp
  have hR : K.rd (Ω₀ ≫ (H ◁ χ)) (t₀, K.pt H A b X) (t₀, o) =
      ∑ b₁, ∑ h, K.passCut H t₀ t₀ b b₁ * K.rd Ω₀ (t₀, K.pt H H b₁ h) (t₀, o) * K.rd χ (t₀, X) (t₀, h) := by
    rw [K.rd_comp_pt hΩ₀ (K.act_whiskerLeft hH hχ), K.sum_tens H H]
    simp only [K.rd_whiskerLeft_cut hH hχ t₀ hoff]
    exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun h _ => by ring
  exact hL.symm.trans ((congrArg (fun g => K.rd g (t₀, K.pt H A b X) (t₀, o)) hid).trans hR)

/-- **A cup pushed by a map on its first leg, read at a point**: `Ω₀ (χ ▷ H)` at `(t₀, X b)` is
`Σ_h χ(X | h) Ω₀(h, b)` (the map beside the wire word `H` on the right is read literally). -/
theorem rd_cup_whiskerRight {A H : C} (hH : K.wire H) {χ : H ⟶ A} (hχ : K.act χ) {Ω₀ : 𝟙_ C ⟶ H ⊗ H}
    (hΩ₀ : K.act Ω₀) (t₀ : K.Pt) (o : K.ι (𝟙_ C)) (X : K.ι A) (b : K.ι H) :
    K.rd (Ω₀ ≫ (χ ▷ H)) (t₀, K.pt A H X b) (t₀, o) =
      ∑ h, K.rd χ (t₀, X) (t₀, h) * K.rd Ω₀ (t₀, K.pt H H h b) (t₀, o) := by
  rw [K.rd_comp_pt hΩ₀ (K.act_whiskerRight hH hχ), K.sum_tens H H]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => by
    rw [K.rd_whiskerRight hH hχ]; simp [Ne.symm hb]) (by simp)]
  rw [K.rd_whiskerRight hH hχ]
  simp

end PtRead

end SymPlGH.Evaluation.Odd.Chains
