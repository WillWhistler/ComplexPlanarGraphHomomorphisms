module

public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuum
public import SymPlGH.Core.Native.NativeSameClassProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum of a shore is real and symmetric (Lemmas 15.16 and 15.17)

Lemma 15.16 (the rows of the vacuum), Lemma 15.17.

For the vacuum `P₀` of the fine carrier of a shore (`ShoreSide.Vacuum`), the vacuum row of the coordinate COPY,
`COPY^* (P₀ ⊗ P₀) COPY = P₀ / s`, says that every entry `p` of `P₀` satisfies `p² = p / s`:

* `ShoreSide.Vacuum.entry_mul_self`: `P₀ i j * P₀ i j = s⁻¹ * P₀ i j`;
* `ShoreSide.Vacuum.entry_star`: **every entry of the vacuum is real** (it is `0` or `1 / s`);
* `ShoreSide.Vacuum.transpose_eq`: **the vacuum is symmetric**, `P₀ᵀ = P₀` (it is hermitian and real), so it is
  invariant for the cup of the coordinate COPY.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : SymPlGH.Evaluation.Frames.CodeFamily σ'} {e : Bool → σ'}
  {pt : ∀ b, F.X (e b)} {q : ℕ} {σ : ShoreSide F e pt q}

namespace ShoreSide.Vacuum

variable (ν : σ.Vacuum)

/-- Every entry of the vacuum satisfies `p² = p / s` (the vacuum row of the coordinate COPY). -/
theorem entry_mul_self (i j : σ.S) : ν.P₀ i j * ν.P₀ i j = ((ν.s : ℂ))⁻¹ * ν.P₀ i j := by
  have h := congrFun (congrFun ν.row i) j
  rw [mul_coordinateCopy_apply, coordinateCopy_adjoint_mul_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  exact h

/-- **Every entry of the vacuum is real.** -/
theorem entry_star (i j : σ.S) : star (ν.P₀ i j) = ν.P₀ i j := by
  have h := ν.entry_mul_self i j
  have hs : ((ν.s : ℂ))⁻¹ = (((ν.s : ℝ))⁻¹ : ℝ) := by simp
  by_cases h0 : ν.P₀ i j = 0
  · rw [h0, star_zero]
  · have e : ν.P₀ i j = ((ν.s : ℂ))⁻¹ := mul_right_cancel₀ h0 h
    rw [e, hs, Complex.star_def, Complex.conj_ofReal]

/-- **The vacuum is symmetric**: hermitian with real entries. -/
theorem transpose_eq : ν.P₀ᵀ = ν.P₀ := by
  ext i j
  have h := congrFun (congrFun ν.herm i) j
  rw [Matrix.conjTranspose_apply] at h
  rw [Matrix.transpose_apply, ← h, ν.entry_star]

end ShoreSide.Vacuum

end SymPlGH.Evaluation.Odd
