module

public import SymPlGH.Core.Rational.RationalNormalizedClearedRelaxation
public import SymPlGH.Core.Rational.RationalNormalizedRealRelaxation

/-!
# Real denominator clearing for normalized LP relaxation

The same positive integer row scale that preserves rational relaxed
solutions also preserves every real relaxed point. This identifies
the real polytope with the integer-row presentation used by a solver.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

private theorem rationalClearedRow_real_coefficient
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) (j : Fin n) :
    ((rationalMatrixClearedCoefficients A b row j : ℤ) : ℝ) =
      (rationalRowDenominator Finset.univ
        (A row) (b row) : ℝ) * (A row j : ℝ) := by
  have hrat := rationalClearedCoefficient_cast
    (rationalRowDenominator Finset.univ (A row) (b row))
    (A row j)
    (rationalRowDenominator_dvd_coeff
      Finset.univ (A row) (b row) j (Finset.mem_univ j))
  change (rationalMatrixClearedCoefficients A b row j : ℚ) =
    (rationalRowDenominator Finset.univ
      (A row) (b row) : ℚ) * A row j at hrat
  exact_mod_cast hrat

private theorem rationalClearedRow_real_rhs
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    ((rationalMatrixClearedRHS A b row : ℤ) : ℝ) =
      (rationalRowDenominator Finset.univ
        (A row) (b row) : ℝ) * (b row : ℝ) := by
  have hrat := rationalClearedCoefficient_cast
    (rationalRowDenominator Finset.univ (A row) (b row))
    (b row)
    (rationalRowDenominator_dvd_rhs
      Finset.univ (A row) (b row))
  change (rationalMatrixClearedRHS A b row : ℚ) =
    (rationalRowDenominator Finset.univ
      (A row) (b row) : ℚ) * b row at hrat
  exact_mod_cast hrat

/-- A cleared integer row's real residual is the original residual
multiplied by its positive integer denominator. -/
theorem rationalClearedRow_real_residual_eq
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℝ) (row : Fin m) :
    (∑ j : Fin n,
      (rationalMatrixClearedCoefficients A b row j : ℝ) * y j) -
        (rationalMatrixClearedRHS A b row : ℝ) =
      (rationalRowDenominator Finset.univ
        (A row) (b row) : ℝ) *
        ((A.map (Rat.castHom ℝ) *ᵥ y) row - (b row : ℝ)) := by
  let D := rationalRowDenominator Finset.univ (A row) (b row)
  have hcoeff (j : Fin n) :
      (rationalMatrixClearedCoefficients A b row j : ℝ) =
        (D : ℝ) * (A row j : ℝ) :=
    rationalClearedRow_real_coefficient A b row j
  have hrhs :
      (rationalMatrixClearedRHS A b row : ℝ) =
        (D : ℝ) * (b row : ℝ) :=
    rationalClearedRow_real_rhs A b row
  calc
    _ = (D : ℝ) *
          (∑ j : Fin n, (A row j : ℝ) * y j) -
          (D : ℝ) * (b row : ℝ) := by
      rw [hrhs, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoeff j]
      ring
    _ = (D : ℝ) *
          ((A.map (Rat.castHom ℝ) *ᵥ y) row -
            (b row : ℝ)) := by
      change _ = (D : ℝ) *
        ((∑ j : Fin n,
          (Rat.castHom ℝ) (A row j) * y j) -
          (b row : ℝ))
      have hcast :
          (∑ j : Fin n,
            (Rat.castHom ℝ) (A row j) * y j) =
          ∑ j : Fin n, (A row j : ℝ) * y j := by
        apply Finset.sum_congr rfl
        intro j _
        rfl
      rw [hcast]
      ring

/-- Rowwise clearing scales the real absolute-coefficient sum by
the same positive denominator. -/
theorem rationalClearedRow_real_absScale_eq
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    (∑ j : Fin n,
      |(rationalMatrixClearedCoefficients A b row j : ℝ)|) =
      (rationalRowDenominator Finset.univ
        (A row) (b row) : ℝ) *
        ∑ j : Fin n, |(A row j : ℝ)| := by
  let D := rationalRowDenominator Finset.univ (A row) (b row)
  have hD : (0 : ℝ) ≤ D := by
    exact_mod_cast (rationalRowDenominator_pos
      Finset.univ (A row) (b row)).le
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rationalClearedRow_real_coefficient A b row j,
    abs_mul, abs_of_nonneg hD]

/-- The original rational rows and their cleared integer rows define
the same real relaxed region at every real tolerance. -/
theorem rationalNormalized_relaxed_real_clearDenominator_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℝ) (y : Fin n → ℝ) :
    normalizedEqualityRelaxed
      (A.map (Rat.castHom ℝ))
      (fun row => (b row : ℝ)) ε y ↔
    normalizedEqualityRelaxed
      (fun row j =>
        (rationalMatrixClearedCoefficients A b row j : ℝ))
      (fun row => (rationalMatrixClearedRHS A b row : ℝ))
      ε y := by
  refine and_congr_right ?_
  intro _
  refine and_congr_left ?_
  intro _
  constructor
  · intro h row
    let D := rationalRowDenominator Finset.univ (A row) (b row)
    have hD : (0 : ℝ) < D := by
      exact_mod_cast rationalRowDenominator_pos
        Finset.univ (A row) (b row)
    have hres := rationalClearedRow_real_residual_eq A b y row
    have hscale := rationalClearedRow_real_absScale_eq A b row
    change |(∑ j : Fin n,
      (rationalMatrixClearedCoefficients A b row j : ℝ) * y j) -
        (rationalMatrixClearedRHS A b row : ℝ)| ≤
      ε * ∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℝ)|
    rw [hres, hscale, abs_mul, abs_of_nonneg hD.le]
    have horiginal :
        |(A.map (Rat.castHom ℝ) *ᵥ y) row - (b row : ℝ)| ≤
          ε * ∑ j : Fin n, |(A row j : ℝ)| := by
      simpa [Matrix.map_apply, Rat.castHom] using h row
    simpa only [mul_assoc, mul_left_comm, mul_comm]
      using mul_le_mul_of_nonneg_left horiginal hD.le
  · intro h row
    let D := rationalRowDenominator Finset.univ (A row) (b row)
    have hD : (0 : ℝ) < D := by
      exact_mod_cast rationalRowDenominator_pos
        Finset.univ (A row) (b row)
    have hres := rationalClearedRow_real_residual_eq A b y row
    have hscale := rationalClearedRow_real_absScale_eq A b row
    have hrow := h row
    change |(∑ j : Fin n,
      (rationalMatrixClearedCoefficients A b row j : ℝ) * y j) -
        (rationalMatrixClearedRHS A b row : ℝ)| ≤
      ε * ∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℝ)| at hrow
    rw [hres, hscale, abs_mul, abs_of_nonneg hD.le] at hrow
    have hrow' :
        (D : ℝ) *
          |(A.map (Rat.castHom ℝ) *ᵥ y) row - (b row : ℝ)| ≤
          (D : ℝ) *
            (ε * ∑ j : Fin n, |(A row j : ℝ)|) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hrow
    have hOriginal := (mul_le_mul_iff_of_pos_left hD).mp hrow'
    simpa [Matrix.map_apply, Rat.castHom] using hOriginal

end SymPlGH.Core
