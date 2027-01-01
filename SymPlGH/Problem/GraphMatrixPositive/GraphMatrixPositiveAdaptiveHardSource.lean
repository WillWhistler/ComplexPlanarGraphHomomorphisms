module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExactPositivePower
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareExactReduction

@[expose] public section

attribute [local simp] Function.swap

/-!
# Positive-table source for connected graph-matrix hardness

The connected positive-diagonal case reduces to a strictly positive
rank-two matrix by a fixed number of series-square substitutions.
The strictly positive source is stated at the exact adaptive strength
used by the graph-matrix hardness route.
-/

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement

/-- Exact adaptive hardness for each fixed symmetric, strictly
positive, rank-two-or-higher algebraic graph matrix. -/
def BGPositiveMatrixAdaptiveHardSource : Prop :=
  ∀ {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (realize : P.K →+* ℝ),
    Function.Injective realize →
    (∀ i j, M i j = M j i) →
    (∀ i j, 0 < realize (M i j)) →
    2 ≤ M.rank →
    GraphMatrixStructuredTuringHard P M

/-- The positive-table source and exact series-square reduction imply
adaptive hardness for connected nonnegative matrices with positive
diagonal. -/
theorem graphMatrixStructuredTuringHard_of_connected_positive_diagonal
    (hsource : BGPositiveMatrixAdaptiveHardSource)
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (realize : P.K →+* ℝ)
    (hinjective : Function.Injective realize)
    (hsymm : ∀ i j, M i j = M j i)
    (hnonneg : ∀ i j, 0 ≤ realize (M i j))
    (hdiag : ∀ i, 0 < realize (M i i))
    (root : Fin d)
    (hconnected : symmetricSupportComponent M root = Set.univ)
    (hrank : 2 ≤ M.rank) :
    GraphMatrixStructuredTuringHard P M := by
  obtain ⟨t, hpositive, hrankPower⟩ :=
    exists_exact_positive_rank_two_two_power M realize hinjective
      hsymm hnonneg hdiag root hconnected hrank
  have htranspose : M.transpose = M := by
    ext i j
    exact hsymm j i
  have hsymmPower : ∀ i j,
      (M ^ (2 ^ t)) i j = (M ^ (2 ^ t)) j i := by
    intro i j
    have ht : (M ^ (2 ^ t)).transpose = M ^ (2 ^ t) := by
      rw [Matrix.transpose_pow, htranspose]
    simpa only [Matrix.transpose_apply] using
      (congrArg (fun B : Matrix (Fin d) (Fin d) P.K => B i j) ht).symm
  have hpower : GraphMatrixStructuredTuringHard P
      (M ^ (2 ^ t) : Matrix (Fin d) (Fin d) P.K) :=
    hsource P (M ^ (2 ^ t)) realize hinjective
      hsymmPower hpositive hrankPower
  exact graphMatrixStructuredTuringHard_of_two_power P M t hpower

end SymPlGH.Problem.GraphMatrix
