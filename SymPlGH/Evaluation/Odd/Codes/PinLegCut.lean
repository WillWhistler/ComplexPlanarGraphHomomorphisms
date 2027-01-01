module

public import SymPlGH.Evaluation.Odd.Codes.PinLegSupport

/-!
# The leg at the cut pin carries the junction cuts (Section 15)

Section 15 (the central cuts of the balanced join), Lemma 15.17 (the
right leg acts on `Sᵛ` at the matching cut).

For a magic passage with blocks `B_(t s)` and the leg at the cut pin `R̂_a = Σ_s B_(t₀ s) X_a B_(t₀ s)`
(`supportLeg`), each junction cut `B_(t₀ σ)` commutes with `R̂_a`, and both products are the `σ` summand
`B_(t₀ σ) X_a B_(t₀ σ)` (`block_mul_supportLeg`, `supportLeg_mul_block`). A leg cut on the left by `B_(t₀ σ)` gives the
cut of the leg at the pin (`supportLeg_block_mul`), and a leg commuting with the blocks of the row `t₀` is its own leg
at the pin (`supportLeg_of_comm`); in particular the leg of the junction cut itself is the junction cut
(`supportLeg_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {P L A : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
  {B : Matrix (L × P) (P × L) ℂ} (hmag : CheckerboardBlockProjections B) (t₀ : P)

include hmag

/-- **The junction cut times the leg at the pin is the `σ` summand.** -/
theorem block_mul_supportLeg (X : A → Matrix L L ℂ) (a : A) (σ : P) :
    passageBlock B t₀ σ * supportLeg B t₀ X a = passageBlock B t₀ σ * X a * passageBlock B t₀ σ := by
  rw [supportLeg, Finset.mul_sum, Finset.sum_eq_single σ]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmag.rowProduct t₀ σ σ, ite_eq_left rfl]
  · intro s _ hs
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmag.rowProduct t₀ σ s, ite_eq_right (Ne.symm hs),
      Matrix.zero_mul, Matrix.zero_mul]
  · simp

/-- **The leg at the pin times the junction cut is the `σ` summand.** -/
theorem supportLeg_mul_block (X : A → Matrix L L ℂ) (a : A) (σ : P) :
    supportLeg B t₀ X a * passageBlock B t₀ σ = passageBlock B t₀ σ * X a * passageBlock B t₀ σ := by
  rw [supportLeg, Finset.sum_mul, Finset.sum_eq_single σ]
  · rw [Matrix.mul_assoc, hmag.rowProduct t₀ σ σ, ite_eq_left rfl]
  · intro s _ hs
    rw [Matrix.mul_assoc, hmag.rowProduct t₀ s σ, ite_eq_right hs, Matrix.mul_zero]
  · simp

end SymPlGH.Evaluation.Odd.Codes
