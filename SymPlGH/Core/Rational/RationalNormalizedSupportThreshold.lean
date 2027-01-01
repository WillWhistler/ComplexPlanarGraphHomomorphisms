module

public import SymPlGH.Core.Rational.RationalNormalizedPositiveMinor
public import SymPlGH.Core.Rational.RationalConvexMaximalSupport

/-!
# Source-relative threshold queries for normalized rational support

The positive-coordinate gap turns each support question for a
normalized nonnegative rational system into feasibility of the same
system with one explicit lower bound. A maximal common-support point
has exactly the coordinates accepted by these threshold queries.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical

/-- The exact rational threshold determined by the complete framed
augmented matrix, including its normalization row and right side. -/
def rationalNormalizedSourceGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℚ :=
  (1 : ℚ) / (2 ^ (8 *
    ((listBitEncoding (listBitEncoding ratBitEncoding)).size
      (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2) : ℕ)

/-- The source gap of a normalized rational system is positive. -/
theorem rationalNormalizedSourceGap_pos
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    0 < rationalNormalizedSourceGap A b := by
  unfold rationalNormalizedSourceGap
  positivity

/-- A coordinate is positive at some feasible point exactly when a
feasible point reaches the explicit source-relative threshold. -/
theorem rationalNormalized_positive_iff_thresholdFeasible
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (hunit : ∀ j, A unitRow j = 1)
    (hunitRHS : b unitRow = 1)
    (chosen : Fin n) :
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧ 0 < x chosen) ↔
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        rationalNormalizedSourceGap A b ≤ x chosen) := by
  constructor
  · rintro ⟨x, hx, hsolve, hchosen⟩
    obtain ⟨y, hy, hysolve, _, hgap⟩ :=
      rationalNormalized_positiveCoordinate_sourceGap
        A b unitRow x chosen hunit hunitRHS hx hsolve hchosen
    exact ⟨y, hy, hysolve, hgap⟩
  · rintro ⟨x, hx, hsolve, hthreshold⟩
    exact ⟨x, hx, hsolve,
      lt_of_lt_of_le (rationalNormalizedSourceGap_pos A b) hthreshold⟩

/-- Positivity of any selected coordinate mass is equivalent to one
threshold feasibility query at an index in that selected set. -/
theorem rationalNormalized_selectedMass_pos_iff_thresholdFeasible
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (hunit : ∀ j, A unitRow j = 1)
    (hunitRHS : b unitRow = 1)
    (selected : Finset (Fin n)) :
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        0 < ∑ i ∈ selected, x i) ↔
    (∃ chosen ∈ selected, ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        rationalNormalizedSourceGap A b ≤ x chosen) := by
  constructor
  · rintro ⟨x, hx, hsolve, hsum⟩
    obtain ⟨chosen, hchosen, hpositive⟩ :=
      (Finset.sum_pos_iff_of_nonneg
        (fun i hi => hx i)).mp hsum
    obtain ⟨y, hy, hysolve, hthreshold⟩ :=
      (rationalNormalized_positive_iff_thresholdFeasible
        A b unitRow hunit hunitRHS chosen).mp
          ⟨x, hx, hsolve, hpositive⟩
    exact ⟨chosen, hchosen, y, hy, hysolve, hthreshold⟩
  · rintro ⟨chosen, hchosen, x, hx, hsolve, hthreshold⟩
    have hpositive : 0 < x chosen :=
      lt_of_lt_of_le (rationalNormalizedSourceGap_pos A b) hthreshold
    refine ⟨x, hx, hsolve, ?_⟩
    apply (Finset.sum_pos_iff_of_nonneg (fun i hi => hx i)).mpr
    exact ⟨chosen, hchosen, hpositive⟩

/-- At any feasible normalized system, one rational feasible point
has positive coordinates exactly where the corresponding threshold
feasibility queries succeed. -/
theorem rationalNormalized_exists_maximalThresholdSupport
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (hunit : ∀ j, A unitRow j = 1)
    (hunitRHS : b unitRow = 1)
    (hne : ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) :
    ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
      ∀ chosen : Fin n,
        (0 < x chosen ↔
          ∃ y : Fin n → ℚ,
            (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧
              rationalNormalizedSourceGap A b ≤ y chosen) := by
  have hne' :
      ∃ x : Fin n → ℚ,
        A.mulVecLin x = b ∧ ∀ j, 0 ≤ x j := by
    obtain ⟨x, hx, hsolve⟩ := hne
    exact ⟨x, by simpa only [Matrix.mulVecLin_apply] using hsolve, hx⟩
  obtain ⟨x, hsolve, hx, hmax⟩ :=
    rationalLinearFeasible_maximalCommonSupport A.mulVecLin b hne'
  refine ⟨x, hx, ?_, ?_⟩
  · simpa only [Matrix.mulVecLin_apply] using hsolve
  · intro chosen
    constructor
    · intro hpositive
      obtain ⟨y, hyA, hy, hypositive⟩ := (hmax chosen).mp hpositive
      exact (rationalNormalized_positive_iff_thresholdFeasible
        A b unitRow hunit hunitRHS chosen).mp
          ⟨y, hy, by simpa only [Matrix.mulVecLin_apply] using hyA,
            hypositive⟩
    · rintro ⟨y, hy, hyA, hythreshold⟩
      have hypositive : 0 < y chosen :=
        lt_of_lt_of_le (rationalNormalizedSourceGap_pos A b) hythreshold
      exact (hmax chosen).mpr
        ⟨y, by simpa only [Matrix.mulVecLin_apply] using hyA,
          hy, hypositive⟩

end SymPlGH.Core
