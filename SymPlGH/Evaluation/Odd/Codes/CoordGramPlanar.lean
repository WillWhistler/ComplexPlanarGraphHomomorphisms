module

public import SymPlGH.Evaluation.Odd.Codes.CoordPointGram

/-!
# The Gram coefficients of a code at one pin as the planar partial trace (Lemma 15.17)

Lemma 15.17 (the positive partial trace of the projection onto `J` through two cups side by
side is `κ` times the pair of units), Lemma 15.17 (the points act by orthogonal projections).

For an action at one pin by legs `R_a ⊗ L_b` with the adjoint coefficients `ĉ(a', a)` on the right leg and `(Q ĉ)(b, b')`
on the left leg, the right module law reversed (`R_a R_a' = Σ μ(c | a', a) R_c`) and the left one twisted by `Q`:

* `gramE_cut_fix`: the range block `E(x, x') = Σ_y i(t₀, x) conj i(t₀, x')` of a code whose rows at `t₀` are fixed by a
  Hermitian `Q` on the second letter is fixed by `Q` on its second input;
* `coordGramCoeff_of_planar`: **the Gram coefficients are the planar contraction**
  `Σ c(u₁, x₁') c(x₂', u₂) E(x₁ x₂ | x₁' x₂') μ(g | u₁, x₁) μ(h | x₂, u₂)` — `Q` is absorbed by the code — so when the
  contraction is `κ η(g) η(h)`, so are the coefficients;
* `coordPointAct_coisometry_of_planar`: then `Σ_y Q_y Q_yᴴ = κ 1` when the pair of units acts as `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {W H P A₁ A₂ Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype P]
  [DecidableEq P] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The range block of a code at a pin is fixed on its second input by a Hermitian matrix fixing its rows.** -/
theorem gramE_cut_fix (i : Matrix W H ℂ) (e : W ≃ (P × A₁) × A₂) (t₀ : P) (Q : Matrix A₂ A₂ ℂ)
    (hQh : ∀ b b', star (Q b b') = Q b' b)
    (hQi : ∀ a b₁ y, ∑ b, Q b₁ b * i (e.symm ((t₀, a), b)) y = i (e.symm ((t₀, a), b₁)) y)
    (x₁ : A₁) (x₂ : A₂) (a : A₁) (b₁ : A₂) :
    ∑ b, (∑ y, i (e.symm ((t₀, x₁), x₂)) y * star (i (e.symm ((t₀, a), b)) y)) * Q b b₁ =
      ∑ y, i (e.symm ((t₀, x₁), x₂)) y * star (i (e.symm ((t₀, a), b₁)) y) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hQi a b₁ y, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', hQh]
  ring

/-- **The Gram coefficients of a code at one pin are the planar contraction of the cups, the range block and the
products** (Lemma 15.17): with `c₁ = ĉ`, `c₂ = Q ĉ`, the right product reversed and the left one plain, `Q` is
absorbed by the range block (`hEQ`), and the coefficients are `κ η(g) η(h)` when the contraction is. -/
theorem coordGramCoeff_of_planar (i : Matrix W H ℂ) (e : W ≃ (P × A₁) × A₂) (t₀ : P) (c₁ : A₁ → A₁ → ℂ)
    (c₂ : A₂ → A₂ → ℂ) (μ₁ : A₁ → A₁ → A₁ → ℂ) (μ₂ : A₂ → A₂ → A₂ → ℂ) (Q : Matrix A₂ A₂ ℂ)
    (E : A₁ → A₂ → A₁ → A₂ → ℂ)
    (hEi : ∀ x₁ x₂ a b, ∑ y, i (e.symm ((t₀, x₁), x₂)) y * star (i (e.symm ((t₀, a), b)) y) = E x₁ x₂ a b)
    (hEQ : ∀ x₁ x₂ a b₁, ∑ b, E x₁ x₂ a b * Q b b₁ = E x₁ x₂ a b₁) (κ : ℂ) (η₁ : A₁ → ℂ) (η₂ : A₂ → ℂ)
    (hpl : ∀ g h, ∑ x₁, ∑ x₂, ∑ a, ∑ u₁, ∑ v₂, ∑ x₂', μ₂ h x₂ v₂ * (μ₁ g u₁ x₁ *
      (E x₁ x₂ a x₂' * c₂ x₂' v₂ * c₁ u₁ a)) = κ * (η₁ g * η₂ h)) (z : A₁ × A₂) :
    coordGramCoeff i e t₀ (fun a' a => c₁ a' a) (fun b' b => ∑ b₁, Q b b₁ * c₂ b₁ b') (fun c a a' => μ₁ c a' a)
      (fun d b b' => μ₂ d b b') z = κ * (η₁ z.1 * η₂ z.2) := by
  rw [← hpl z.1 z.2, coordGramCoeff]
  simp only [hEi, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_last_first_three]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
  calc ∑ b, E x₁ x₂ a b * (c₁ u₁ a * ∑ b₁, Q b b₁ * c₂ b₁ v₂) * (μ₁ z.1 u₁ x₁ * μ₂ z.2 x₂ v₂)
      = ∑ b₁, (∑ b, E x₁ x₂ a b * Q b b₁) * (c₂ b₁ v₂ * c₁ u₁ a * (μ₁ z.1 u₁ x₁ * μ₂ z.2 x₂ v₂)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ x₂', μ₂ z.2 x₂ v₂ * (μ₁ z.1 u₁ x₁ * (E x₁ x₂ a x₂' * c₂ x₂' v₂ * c₁ u₁ a)) :=
        Finset.sum_congr rfl fun b₁ _ => by rw [hEQ]; ring

/-- **The point actions of a code at one pin are coisometric, `Σ_y Q_y Q_yᴴ = κ 1`, when the planar contraction of
the cups, the range block and the products is `κ` times the pair of units and the pair of units acts as `1`**
(Lemma 15.17). -/
theorem coordPointAct_coisometry_of_planar (i : Matrix W H ℂ) (e : W ≃ (P × A₁) × A₂) (t₀ : P)
    (R : A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hA : ∀ w, A w = if (e w).1.1 = t₀ then R (e w).1.2 ⊗ₖ L (e w).2 else 0)
    (c₁ : A₁ → A₁ → ℂ) (c₂ : A₂ → A₂ → ℂ) (Q : Matrix A₂ A₂ ℂ)
    (hAd : ∀ a b, (R a ⊗ₖ L b)ᴴ = ∑ a', ∑ b', (c₁ a' a * ∑ b₁, Q b b₁ * c₂ b₁ b') • (R a' ⊗ₖ L b'))
    (μ₁ : A₁ → A₁ → A₁ → ℂ) (μ₂ : A₂ → A₂ → A₂ → ℂ)
    (hRm : ∀ a a', R a * R a' = ∑ c, μ₁ c a' a • R c)
    (hLt : ∀ b b', ∑ b₁, Q b₁ b • (L b₁ * L b') = ∑ d, μ₂ d b b' • L d)
    (hQh : ∀ b b', star (Q b b') = Q b' b)
    (hQi : ∀ a b₁ y, ∑ b, Q b₁ b * i (e.symm ((t₀, a), b)) y = i (e.symm ((t₀, a), b₁)) y)
    (E : A₁ → A₂ → A₁ → A₂ → ℂ)
    (hEi : ∀ x₁ x₂ a b, ∑ y, i (e.symm ((t₀, x₁), x₂)) y * star (i (e.symm ((t₀, a), b)) y) = E x₁ x₂ a b)
    (κ : ℂ) (η₁ : A₁ → ℂ) (η₂ : A₂ → ℂ)
    (hpl : ∀ g h, ∑ x₁, ∑ x₂, ∑ a, ∑ u₁, ∑ v₂, ∑ x₂', μ₂ h x₂ v₂ * (μ₁ g u₁ x₁ *
      (E x₁ x₂ a x₂' * c₂ x₂' v₂ * c₁ u₁ a)) = κ * (η₁ g * η₂ h))
    (hυ : ∑ z : A₁ × A₂, (η₁ z.1 * η₂ z.2) • (R z.1 ⊗ₖ L z.2) = 1) :
    ∑ y, coordPointAct i A y * (coordPointAct i A y)ᴴ = κ • (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) := by
  have hEQ : ∀ x₁ x₂ a b₁, ∑ b, E x₁ x₂ a b * Q b b₁ = E x₁ x₂ a b₁ := fun x₁ x₂ a b₁ => by
    simp only [← hEi]
    exact gramE_cut_fix i e t₀ Q hQh hQi x₁ x₂ a b₁
  rw [coordPointAct_gram_eq_act i e t₀ R L A hA (fun a' a => c₁ a' a) (fun b' b => ∑ b₁, Q b b₁ * c₂ b₁ b') hAd
    (fun c a a' => μ₁ c a' a) (fun d b b' => μ₂ d b b') Q hRm hLt hQi, ← hυ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [coordGramCoeff_of_planar i e t₀ c₁ c₂ μ₁ μ₂ Q E hEi hEQ κ η₁ η₂ hpl z, smul_smul]

end SymPlGH.Evaluation.Odd.Codes
