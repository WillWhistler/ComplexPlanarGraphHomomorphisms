module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCentreParts

/-!
# The middle identity from the leg form of the middle and the first unit insertion (Lemma 15.17)

Lemma 15.17 (the middle action of a point through the
two legs), Lemma 15.17.

At the copied pin the middle of the comparison code is a sum of products of the two legs,
`Q_l = c Σ_(a, b') E((a, b'), l) X_a ⊗ X'_(b')`, and the second legs have the traces of the unit,
`tr X'_(b') = τ conj(η_(b'))`. For the head `F = D ⊗ 1`, the conjugate middle traces are then the adjoint embedding of
a first unit insertion: `conj tr(F Q_l (B ⊗ 1)) = (Eᴴ (u ⊗ η))_l` with `u_a = conj(c τ tr(D X_a B))`
(`conj_middleTrace_eq`). So if every first unit insertion `Eᴴ (v ⊗ η)` lies in the range of the columns `g` (from
`Eᴴ d₁ = Eᴴ d₁ Π` and `Eᴴ d₁ I = f Eᴴ_Z`), and `g gᴴ g = k g` with `k` real, the middle identity holds
(`mid_of_legForm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {H A A' Y₁ Y₂ : Type} [Fintype H] [DecidableEq H] [Fintype A] [Fintype A'] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The conjugate middle traces are the adjoint embedding of a first unit insertion** (Lemma 15.17). -/
theorem conj_middleTrace_eq (E : Matrix (A × A') H ℂ) (c τ : ℂ) (X : A → Matrix Y₁ Y₁ ℂ)
    (X' : A' → Matrix Y₂ Y₂ ℂ) (η : A' → ℂ) (htr : ∀ b, (X' b).trace = τ * star (η b))
    (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (hQ : ∀ l, Q l = ∑ p, (c * E p l) • (X p.1 ⊗ₖ X' p.2))
    (D B : Matrix Y₁ Y₁ ℂ) (l : H) :
    star ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      (Eᴴ *ᵥ fun p => star (c * τ * (D * X p.1 * B).trace) * η p.2) l := by
  have h1 : ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      ∑ p, c * E p l * ((D * X p.1 * B).trace * (τ * star (η p.2))) := by
    rw [hQ l, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_kronecker, htr, smul_eq_mul]
  rw [h1, star_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [star_mul', star_star]
  ring

end SymPlGH.Evaluation.Odd.Codes
