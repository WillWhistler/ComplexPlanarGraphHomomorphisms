module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidHerm
public import SymPlGH.Evaluation.Odd.Codes.CoordPointActDagger
public import SymPlGH.Evaluation.Odd.Codes.CoordMidSupport

/-!
# Self-adjoint point actions from the coisometry of the code (Lemma 15.17)

Lemma 15.17 (the positive partial trace of the projection onto J), Lemma 15.17 (the points
act by orthogonal projections; S a *-representation).

* `herm_of_coisometry`: **orthogonal idempotents `Q_y` with `Σ_y Q_y Q_yᴴ = κ 1` are self-adjoint.** Indeed
  `Q_c (Σ_y Q_y Q_yᴴ) = Q_c Q_cᴴ`, so `Q_c Q_cᴴ = κ Q_c`, and an idempotent with `Q Qᴴ = κ Q` is self-adjoint.
* `coordPointAct_gram_eq_act`: **for an action at one pin, `A_w = δ_(t t₀) R_a ⊗ L_b`, the Gram sum
  `Σ_y Q_y Q_yᴴ` of the point actions is the action of the coefficients `coordGramCoeff`**: the range projection of
  the code at `t₀` bent by the adjoint coefficients of the legs (`hAd`, product form) and multiplied by the legs
  (`hRm`, and the left law twisted by `Q` with the code fixed by `Q`).
* `coordPointAct_herm_of_gram`: the point actions of a COPY code are self-adjoint when these coefficients are `κ`
  times coefficients acting as `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

variable {W H P A₁ A₂ Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype P]
  [DecidableEq P] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- Four sums with the last brought to the front. -/
theorem sum_last_first_four {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (F : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d :=
  (Finset.sum_congr rfl fun a _ => sum_last_first_three (F a)).trans Finset.sum_comm

/-- **The Gram coefficients of a code at one pin**: the range projection `E(x, x') = Σ_y i(x, y) conj i(x', y)` at
`t₀`, bent on its second index by the adjoint coefficients `c₁ ⊗ c₂` of the legs and multiplied by the legs:
`z(g, h) = Σ E(x, x') c₁(u₁, x'₁) c₂(u₂, x'₂) μR(g | x₁, u₁) μL(h | x₂, u₂)`. -/
def coordGramCoeff (i : Matrix W H ℂ) (e : W ≃ (P × A₁) × A₂) (t₀ : P) (c₁ : A₁ → A₁ → ℂ) (c₂ : A₂ → A₂ → ℂ)
    (μR : A₁ → A₁ → A₁ → ℂ) (μL : A₂ → A₂ → A₂ → ℂ) (z : A₁ × A₂) : ℂ :=
  ∑ x : A₁ × A₂, ∑ x' : A₁ × A₂, ∑ u : A₁ × A₂,
    (∑ y, i (e.symm ((t₀, x.1), x.2)) y * star (i (e.symm ((t₀, x'.1), x'.2)) y)) *
      (c₁ u.1 x'.1 * c₂ u.2 x'.2) * (μR z.1 x.1 u.1 * μL z.2 x.2 u.2)

/-- **The Gram sum of the point actions at one pin is the action of the Gram coefficients** (Lemma 15.17): from the
adjoint law of the legs in product form (`hAd`), the right module law (`hRm`), the left module law twisted by `Q`
(`hLt`) and the code fixed by `Q` at `t₀` (`hQi`). -/
theorem coordPointAct_gram_eq_act (i : Matrix W H ℂ) (e : W ≃ (P × A₁) × A₂) (t₀ : P)
    (R : A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hA : ∀ w, A w = if (e w).1.1 = t₀ then R (e w).1.2 ⊗ₖ L (e w).2 else 0)
    (c₁ : A₁ → A₁ → ℂ) (c₂ : A₂ → A₂ → ℂ)
    (hAd : ∀ a b, (R a ⊗ₖ L b)ᴴ = ∑ a', ∑ b', (c₁ a' a * c₂ b' b) • (R a' ⊗ₖ L b'))
    (μR : A₁ → A₁ → A₁ → ℂ) (μL : A₂ → A₂ → A₂ → ℂ) (Q : Matrix A₂ A₂ ℂ)
    (hRm : ∀ a a', R a * R a' = ∑ c, μR c a a' • R c)
    (hLt : ∀ b b', ∑ b₁, Q b₁ b • (L b₁ * L b') = ∑ d, μL d b b' • L d)
    (hQi : ∀ a b₁ y, ∑ b, Q b₁ b * i (e.symm ((t₀, a), b)) y = i (e.symm ((t₀, a), b₁)) y) :
    ∑ y, coordPointAct i A y * (coordPointAct i A y)ᴴ =
      ∑ z : A₁ × A₂, coordGramCoeff i e t₀ c₁ c₂ μR μL z • (R z.1 ⊗ₖ L z.2) := by
  set f : H → A₁ × A₂ → ℂ := fun y x => i (e.symm ((t₀, x.1), x.2)) y with hf
  set B : A₁ × A₂ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ := fun z => R z.1 ⊗ₖ L z.2 with hB
  have hQ : ∀ y, coordPointAct i A y = ∑ x : A₁ × A₂, f y x • B x := fun y => by
    rw [coordPointAct_of_support i e t₀ R L A hA y, Fintype.sum_prod_type]
  have hBd : ∀ x', (B x')ᴴ = ∑ u : A₁ × A₂, (c₁ u.1 x'.1 * c₂ u.2 x'.2) • B u := fun x' => by
    rw [hB]
    simp only
    rw [hAd, Fintype.sum_prod_type]
  -- the left leg twisted by `Q` multiplies as the plain leg against the code
  have hkey : ∀ (y : H) (Xm : Matrix Y₁ Y₁ ℂ) (a : A₁) (b' : A₂),
      ∑ b, f y (a, b) • (Xm ⊗ₖ (L b * L b')) = ∑ b, f y (a, b) • (Xm ⊗ₖ ∑ d, μL d b b' • L d) := by
    intro y Xm a b'
    exact sum_smul_kron_leftLeg_of_fix (fun p g => i (e.symm ((p.1, p.2.1), p.2.2)) g) L
      (fun d p => μL d p.1 p.2) t₀ Q hLt (fun a b₁ y => hQi a b₁ y) Xm a y b'
  have hprod : ∀ y x', ∑ x : A₁ × A₂, f y x • (B x * B x') =
      ∑ x : A₁ × A₂, f y x • ∑ z : A₁ × A₂, (μR z.1 x.1 x'.1 * μL z.2 x.2 x'.2) • B z := by
    intro y x'
    have e1 : ∀ x : A₁ × A₂, B x * B x' = (R x.1 * R x'.1) ⊗ₖ (L x.2 * L x'.2) := fun x => by
      rw [hB, ← Matrix.mul_kronecker_mul]
    simp only [e1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hkey]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine congrArg (HSMul.hSMul _) ?_
    simp only [hB, hRm, sum_kronecker_coordMid, kronecker_sum_coordMid, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring_nf
  have hy : ∀ y, coordPointAct i A y * (coordPointAct i A y)ᴴ =
      ∑ z : A₁ × A₂, (∑ x : A₁ × A₂, ∑ x' : A₁ × A₂, ∑ u : A₁ × A₂,
        f y x * star (f y x') * (c₁ u.1 x'.1 * c₂ u.2 x'.2) * (μR z.1 x.1 u.1 * μL z.2 x.2 u.2)) • B z := by
    intro y
    have h1 : coordPointAct i A y * (coordPointAct i A y)ᴴ =
        ∑ x' : A₁ × A₂, ∑ u : A₁ × A₂, (star (f y x') * (c₁ u.1 x'.1 * c₂ u.2 x'.2)) •
          ∑ x : A₁ × A₂, f y x • (B x * B u) := by
      rw [hQ y, Matrix.conjTranspose_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Matrix.conjTranspose_smul, hBd x', Matrix.mul_smul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_smul, smul_smul, Finset.sum_mul]
      simp only [Matrix.smul_mul]
    rw [h1]
    simp only [hprod, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [sum_last_first_four]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sum_last_first_three]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun u _ => by
      congr 1; ring
  rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_smul, coordGramCoeff]
  refine congrArg (· • B z) ?_
  simp only [Finset.sum_mul]
  symm
  rw [sum_last_first_four]

end SymPlGH.Evaluation.Odd.Codes
