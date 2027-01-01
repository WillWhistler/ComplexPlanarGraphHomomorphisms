module

public import SymPlGH.Core.Matrix.MatrixStochasticClassAverage
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The class partition of a stochastic wheel Gram

The stochastic class-average theorem identifies the positive support
by the finite maximum principle. A constant positive diagonal fixes
the size of each support class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Matrix
open scoped BigOperators Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A symmetric row stochastic idempotent real matrix is the class averaging matrix of the
    partition given by its positive entries. -/
theorem exists_classAverage_of_symmetric_rowStochastic_idempotent
    (P : Matrix I I ℝ) (stochastic : P ∈ rowStochastic ℝ I)
    (symmetric : P.IsSymm) (idempotent : IsIdempotentElem P) :
    ∃ classes : Setoid I, (∀ i j, classes.r i j ↔ 0 < P i j) ∧
      P = matrixClassAverage classes := by
  have nonnegative (i j : I) : 0 ≤ P i j := nonneg_of_mem_rowStochastic stochastic
  have rows (i : I) : (∑ j, P i j) = 1 := sum_row_of_mem_rowStochastic stochastic i
  have doubly : P ∈ doublyStochastic ℝ I :=
    mem_doublyStochastic_iff_sum.mpr
      ⟨nonnegative, rows, fun j => by simpa only [symmetric.apply j] using rows j⟩
  have positiveDiagonal (i : I) : 0 < P i i := by
    have positiveRow : 0 < ∑ j, P i j := by
      rw [rows i]
      exact zero_lt_one
    obtain ⟨j, _, hj⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun j _ => nonnegative i j)).mp positiveRow
    rw [← idempotent.eq, Matrix.mul_apply]
    apply Finset.sum_pos' (fun j _ => mul_nonneg (nonnegative i j) (nonnegative j i))
    exact ⟨j, Finset.mem_univ j, mul_pos hj (by rwa [symmetric.apply i j])⟩
  have gram : Pᵀ * P = P := by rw [show Pᵀ = P from symmetric, idempotent.eq]
  obtain ⟨_, classes, support, average⟩ :=
    exists_classAverage_of_stochastic_gram_idempotent P doubly positiveDiagonal
      (by rw [gram, idempotent.eq])
  exact ⟨classes, fun i j => by simpa only [gram] using support i j, average⟩

end SymPlGH.Core
