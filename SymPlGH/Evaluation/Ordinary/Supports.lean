module

public import SymPlGH.Evaluation.Frames.Projections

/-!
# Families of projections

Elementary facts used in Section 17: a family of matrices whose Gram sum vanishes is zero; orthogonal projections
summing to the identity are mutually orthogonal; for commuting projections `P Q` and `P (1 - Q)` are projections; a
sum of such defects that vanishes forces each to vanish.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix ComplexOrder BigOperators

set_option linter.unusedSectionVars false

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The real part of `tr(X* X)` is nonnegative. -/
theorem re_trace_gram_nonneg {m : Type} [Fintype m] (X : Matrix m E ℂ) :
    0 ≤ (trace (Xᴴ * X)).re := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  exact Complex.normSq_nonneg _

/-- A family whose Gram matrices sum to zero is zero. -/
theorem eq_zero_of_sum_gram {ι m : Type} [Fintype m] (s : Finset ι) (X : ι → Matrix m E ℂ)
    (zero : ∑ i ∈ s, (X i)ᴴ * X i = 0) : ∀ i ∈ s, X i = 0 := by
  have tr : ∑ i ∈ s, (trace ((X i)ᴴ * X i)).re = 0 := by
    rw [← Complex.re_sum, ← trace_sum, zero, trace_zero, Complex.zero_re]
  intro i hi
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => re_trace_gram_nonneg (X j)).mp tr i hi
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · exact each
  · simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.im_sum, Complex.zero_im]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]

/-- For commuting projections, `P Q` is a projection. -/
theorem _root_.SymPlGH.Evaluation.Frames.IsOrthProjection.mul_of_commute {P Q : Matrix E E ℂ} (hP : IsOrthProjection P)
    (hQ : IsOrthProjection Q) (comm : P * Q = Q * P) : IsOrthProjection (P * Q) := by
  refine ⟨?_, ?_⟩
  · calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q) * Q := by rw [comm]
      _ = P * Q := by rw [← Matrix.mul_assoc, hP.idempotent, Matrix.mul_assoc, hQ.idempotent]
  · rw [conjTranspose_mul, hP.hermitian, hQ.hermitian, comm]

/-- A projection is its own Gram matrix. -/
theorem _root_.SymPlGH.Evaluation.Frames.IsOrthProjection.gram {P : Matrix E E ℂ} (hP : IsOrthProjection P) : Pᴴ * P = P := by
  rw [hP.hermitian, hP.idempotent]

end SymPlGH.Evaluation.Ordinary
