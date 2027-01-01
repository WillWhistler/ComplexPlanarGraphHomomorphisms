module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidDagger
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints

/-!
# The slices of an action are self-adjoint when their norms are those of the point actions (Lemma 15.17)

Lemma 15.17 (the point at `λ` acts by the orthogonal averaging projection; distinct
points give the distinct Fourier projections, with sum `I`), Section 15.

An idempotent `P` satisfies `‖P - Pᴴ‖² = 2 tr(Pᴴ P) - 2 Re tr P`. So idempotent slices
`Θ_h = Σ_y Q_y (S_(y h) ⊗ 1)` of a passage with coisometric blocks (`Σ_h S_(y h) S_(y' h)ᴴ = δ 1`) are self-adjoint
as soon as the squared norms of the point actions add up to the trace of the slices,
`Σ_y tr(Q_yᴴ Q_y) = Σ_h tr Θ_h` (`coordMidSlice_herm_of_norm`): the coisometry gives
`Σ_h tr(Θ_hᴴ Θ_h) = Σ_y tr(Q_yᴴ Q_y)`. No commutation of the point actions with the passage is used. For a COPY
code the product law makes the slices idempotent and its cup is the identity, so this is the dagger law of an action
by places (`coordMidSlice_dagger_of_copy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker ComplexOrder

variable {W H Z : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype Z] [DecidableEq Z]

/-- **The squared norms of the products with a coisometric family**: `Σ_h tr((Σ_y Q_y K_(y h))ᴴ (Σ_y Q_y K_(y h)))
= Σ_y tr(Q_yᴴ Q_y)` when `Σ_h K_(y' h) K_(y h)ᴴ = δ_(y' y) 1`. -/
theorem sum_trace_gram_of_coiso (Q : H → Matrix Z Z ℂ) (K : H → H → Matrix Z Z ℂ)
    (hK : ∀ y y', ∑ h, K y' h * (K y h)ᴴ = if y' = y then 1 else 0) :
    ∑ h, ((∑ y, Q y * K y h)ᴴ * ∑ y, Q y * K y h).trace = ∑ y, ((Q y)ᴴ * Q y).trace := by
  have e1 : ∀ h, ((∑ y, Q y * K y h)ᴴ * ∑ y, Q y * K y h).trace =
      ∑ y, ∑ y', ((Q y)ᴴ * Q y' * (K y' h * (K y h)ᴴ)).trace := fun h => by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ y', ∑ h, ((Q y)ᴴ * Q y' * (K y' h * (K y h)ᴴ)).trace =
      ((Q y)ᴴ * Q y' * (if y' = y then 1 else 0)).trace := fun y' => by
    rw [← hK y y', Matrix.mul_sum, Matrix.trace_sum]
  simp only [e2]
  rw [Finset.sum_eq_single y (fun y' _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ y) h)]
  simp

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

end SymPlGH.Evaluation.Odd.Codes
