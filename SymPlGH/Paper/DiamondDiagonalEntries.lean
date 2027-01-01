module

public import SymPlGH.Hardness.Ordinary.Chart.Saturation

/-!
# Entries of the diamond equal to its diagonal

Lemma 32.1(b) of the paper reads the equal rows of the diamond `◇(Y)` of a
nonnegative positive semidefinite real symmetric `Y` whose nonzero pattern is
a partition `X`: two rows are equal exactly when their indices lie in one part
of the annihilator `ann(X)` (`diam_sameRow_iff_dual`; the annihilator is
`hadamardColumnDual`). The proof gives the finer statement of the named step
after it in Section 32.2: the diagonal of `◇(Y)` is constant, equal to the sum
of the entries of `Y`, and a single entry `◇(Y)(a, a')` equals that diagonal
entry if and only if `a` and `a'` lie in one part of `ann(X)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DiamondDiagonal

open SymPlGH.TwoSorted SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The diagonal of the diamond is the same at every index: the sum of the
entries of `Y` (Section 32.2). -/
theorem realOppositeDiamond_diagonal_eq (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (Y : Matrix C C ℝ) (a a' : C) :
    realOppositeDiamond H Y a a = realOppositeDiamond H Y a' a' := by
  rw [realOppositeDiamond_diagonal H Y hadamard a, realOppositeDiamond_diagonal H Y hadamard a']

/-- **Entries equal to the diagonal** (the step after Lemma 32.1, under the
hypotheses of Lemma 32.1(b)): for a nonnegative positive semidefinite `Y` whose
entry at `(y, y')` is nonzero exactly when `y` and `y'` lie in one part of the
partition `X`, the entry `◇(Y)(a, a')` equals the diagonal entry `◇(Y)(a, a)`
if and only if `a` and `a'` lie in one part of the annihilator of `X`. -/
theorem realOppositeDiamond_eq_diagonal_iff_dual (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (Y : Matrix C C ℝ) (psd : Y.PosSemidef) (nonneg : ∀ y y', 0 ≤ Y y y')
    (X : Setoid C) (support : ∀ y y', Y y y' ≠ 0 ↔ X.r y y') (a a' : C) :
    realOppositeDiamond H Y a a' = realOppositeDiamond H Y a a ↔
      (hadamardColumnDual H hadamard X).r a a' := by
  have dPS := realOppositeDiamond_posSemidef H Y psd nonneg
  have dDiag (b : C) : realOppositeDiamond H Y b b = ∑ x, ∑ y, Y x y :=
    realOppositeDiamond_diagonal H Y hadamard b
  rw [dDiag a, posSemidef_entry_eq_diagonal_iff_row _ dPS _ dDiag a a']
  exact diam_sameRow_iff_dual H hadamard Y psd nonneg X support a a'

/-- The same step with the diagonal entry written out: `◇(Y)(a, a')` equals
the sum of the entries of `Y` if and only if `a` and `a'` lie in one part of
the annihilator of `X`. -/
theorem realOppositeDiamond_eq_sum_iff_dual (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (Y : Matrix C C ℝ) (psd : Y.PosSemidef) (nonneg : ∀ y y', 0 ≤ Y y y')
    (X : Setoid C) (support : ∀ y y', Y y y' ≠ 0 ↔ X.r y y') (a a' : C) :
    realOppositeDiamond H Y a a' = ∑ y, ∑ y', Y y y' ↔
      (hadamardColumnDual H hadamard X).r a a' := by
  rw [← realOppositeDiamond_diagonal H Y hadamard a]
  exact realOppositeDiamond_eq_diagonal_iff_dual H hadamard Y psd nonneg X support a a'

end SymPlGH.Paper.DiamondDiagonal
