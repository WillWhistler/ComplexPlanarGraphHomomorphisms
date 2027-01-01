module

public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
public import SymPlGH.Core.NormalizedEqualityRelaxation

/-!
# Denominator clearing preserves normalized LP relaxations

The row-scaled relaxation uses the sum of absolute coefficients as its
row scale. Clearing a row multiplies both its residual and its scale
by the same positive integer. Thus the rational relaxation is exactly
the relaxation of the integer rows printed by the clearing
program, at every tolerance, including zero.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- The rational value of a cleared row residual is the original
residual multiplied by that row's positive common denominator. -/
theorem rationalClearedRow_residual_eq
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ) (row : Fin m) :
    (∑ j : Fin n,
      (rationalMatrixClearedCoefficients A b row j : ℚ) * y j) -
        (rationalMatrixClearedRHS A b row : ℚ) =
      (rationalRowDenominator Finset.univ (A row) (b row) : ℚ) *
        ((A *ᵥ y) row - b row) := by
  let D := rationalRowDenominator Finset.univ (A row) (b row)
  have hcoeff (j : Fin n) :
      (rationalMatrixClearedCoefficients A b row j : ℚ) =
        (D : ℚ) * A row j := by
    exact rationalClearedCoefficient_cast D (A row j)
      (rationalRowDenominator_dvd_coeff
        Finset.univ (A row) (b row) j (Finset.mem_univ j))
  have hrhs :
      (rationalMatrixClearedRHS A b row : ℚ) =
        (D : ℚ) * b row := by
    exact rationalClearedCoefficient_cast D (b row)
      (rationalRowDenominator_dvd_rhs
        Finset.univ (A row) (b row))
  calc
    _ = (D : ℚ) * (∑ j : Fin n, A row j * y j) -
          (D : ℚ) * b row := by
      rw [hrhs, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoeff j]
      ring
    _ = (D : ℚ) * ((A *ᵥ y) row - b row) := by
      change _ = (D : ℚ) *
        ((∑ j : Fin n, A row j * y j) - b row)
      ring

/-- Clearing a row multiplies its absolute-coefficient scale by the
same positive denominator as its residual. -/
theorem rationalClearedRow_absScale_eq
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    (∑ j : Fin n,
      |(rationalMatrixClearedCoefficients A b row j : ℚ)|) =
      (rationalRowDenominator Finset.univ (A row) (b row) : ℚ) *
        ∑ j : Fin n, |A row j| := by
  let D := rationalRowDenominator Finset.univ (A row) (b row)
  have hD : (0 : ℚ) ≤ D := by
    exact_mod_cast (rationalRowDenominator_pos
      Finset.univ (A row) (b row)).le
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hcoeff :
      (rationalMatrixClearedCoefficients A b row j : ℚ) =
        (D : ℚ) * A row j := by
    exact rationalClearedCoefficient_cast D (A row j)
      (rationalRowDenominator_dvd_coeff
        Finset.univ (A row) (b row) j (Finset.mem_univ j))
  rw [hcoeff, abs_mul, abs_of_nonneg hD]

/-- Row-scaled relaxation is invariant under exact rowwise
denominator clearing. The two systems have identical relaxed points
even when their exact feasible set lies in a proper affine subspace. -/
theorem rationalNormalized_relaxed_clearDenominator_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℚ) (y : Fin n → ℚ) :
    normalizedEqualityRelaxed A b ε y ↔
      normalizedEqualityRelaxed
        (fun row j =>
          (rationalMatrixClearedCoefficients A b row j : ℚ))
        (fun row => (rationalMatrixClearedRHS A b row : ℚ))
        ε y := by
  refine and_congr_right ?_
  intro _
  refine and_congr_left ?_
  intro _
  constructor
  · intro h row
    let D := rationalRowDenominator Finset.univ (A row) (b row)
    have hD : (0 : ℚ) < D := by
      exact_mod_cast rationalRowDenominator_pos
        Finset.univ (A row) (b row)
    have hres := rationalClearedRow_residual_eq A b y row
    have hscale := rationalClearedRow_absScale_eq A b row
    change |(∑ j : Fin n,
      (rationalMatrixClearedCoefficients A b row j : ℚ) * y j) -
        (rationalMatrixClearedRHS A b row : ℚ)| ≤
      ε * ∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℚ)|
    rw [hres, hscale, abs_mul, abs_of_nonneg (show
      (0 : ℚ) ≤ rationalRowDenominator Finset.univ (A row) (b row)
      from hD.le)]
    simpa only [mul_assoc, mul_left_comm, mul_comm]
      using mul_le_mul_of_nonneg_left (h row) hD.le
  · intro h row
    let D := rationalRowDenominator Finset.univ (A row) (b row)
    have hD : (0 : ℚ) < D := by
      exact_mod_cast rationalRowDenominator_pos
        Finset.univ (A row) (b row)
    have hres := rationalClearedRow_residual_eq A b y row
    have hscale := rationalClearedRow_absScale_eq A b row
    have hrow := h row
    change |(∑ j : Fin n,
      (rationalMatrixClearedCoefficients A b row j : ℚ) * y j) -
        (rationalMatrixClearedRHS A b row : ℚ)| ≤
      ε * ∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℚ)| at hrow
    rw [hres, hscale, abs_mul, abs_of_nonneg (show
      (0 : ℚ) ≤ rationalRowDenominator Finset.univ (A row) (b row)
      from hD.le)] at hrow
    have hrow' :
        (D : ℚ) * |(A *ᵥ y) row - b row| ≤
          (D : ℚ) * (ε * ∑ j : Fin n, |A row j|) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hrow
    exact (mul_le_mul_iff_of_pos_left hD).mp hrow'

end SymPlGH.Core
