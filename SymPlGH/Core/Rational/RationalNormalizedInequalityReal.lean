module

public import SymPlGH.Core.Rational.RationalNormalizedInequalitySystem
public import SymPlGH.Core.Rational.RationalNormalizedClearedRelaxationReal

/-!
# Real meaning of the finite normalized inequality system

The finite integer coefficient rows and their real tolerance terms
describe exactly the real row-scaled relaxation. This is the semantic
input specification for a volume-based finite-precision LP solver.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- Real tolerance scale of one named integer inequality. -/
def normalizedInequalityScaleReal
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) : ℝ :=
  match c with
  | .coordinate _ => 1
  | .rowUpper row | .rowLower row =>
      ∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℝ)|
  | .massUpper | .massLower => n

/-- One named integer inequality interpreted over real candidates. -/
def normalizedInequalityRelaxedHoldsReal
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℝ) (y : Fin n → ℝ)
    (c : NormalizedInequality m n) : Prop :=
  (∑ j : Fin n,
    (normalizedInequalityCoefficients A b c j : ℝ) * y j) ≤
      (normalizedInequalityRHS A b c : ℝ) +
        ε * normalizedInequalityScaleReal A b c

private theorem coordinate_sum_real
    {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    (∑ k : Fin n,
      ((if k = j then (-1 : ℤ) else 0 : ℤ) : ℝ) * y k) =
        -y j := by
  simp

private theorem rowLower_sum_real
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℝ) (row : Fin m) :
    (∑ j : Fin n,
      ((-rationalMatrixClearedCoefficients A b row j : ℤ) : ℝ) * y j) =
        -(∑ j : Fin n,
          (rationalMatrixClearedCoefficients A b row j : ℝ) * y j) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- The named real inequalities describe exactly the row-scaled
relaxation of the original rational system for every real tolerance. -/
theorem normalizedInequalityRelaxedHoldsReal_all_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℝ) (y : Fin n → ℝ) :
    (∀ c : NormalizedInequality m n,
      normalizedInequalityRelaxedHoldsReal A b ε y c) ↔
        normalizedEqualityRelaxed
          (A.map (Rat.castHom ℝ))
          (fun row => (b row : ℝ)) ε y := by
  let C : Matrix (Fin m) (Fin n) ℝ :=
    fun row j => (rationalMatrixClearedCoefficients A b row j : ℝ)
  let d : Fin m → ℝ :=
    fun row => (rationalMatrixClearedRHS A b row : ℝ)
  rw [rationalNormalized_relaxed_real_clearDenominator_iff]
  change (∀ c : NormalizedInequality m n,
      normalizedInequalityRelaxedHoldsReal A b ε y c) ↔
    normalizedEqualityRelaxed C d ε y
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hj := h (.coordinate j)
      simp only [normalizedInequalityRelaxedHoldsReal,
        normalizedInequalityCoefficients,
        normalizedInequalityRHS,
        normalizedInequalityScaleReal] at hj
      rw [coordinate_sum_real] at hj
      norm_num at hj
      linarith
    · intro row
      have hu := h (.rowUpper row)
      have hl := h (.rowLower row)
      change (∑ j : Fin n, C row j * y j) ≤
        d row + ε * (∑ j : Fin n, |C row j|) at hu
      change (∑ j : Fin n,
        ((-rationalMatrixClearedCoefficients A b row j : ℤ) : ℝ) *
          y j) ≤
          (-rationalMatrixClearedRHS A b row : ℤ) +
            ε * (∑ j : Fin n, |C row j|) at hl
      rw [rowLower_sum_real] at hl
      simp only [Int.cast_neg] at hl
      change |(∑ j : Fin n, C row j * y j) - d row| ≤
        ε * ∑ j : Fin n, |C row j|
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hu := h .massUpper
      have hl := h .massLower
      simp only [normalizedInequalityRelaxedHoldsReal,
        normalizedInequalityCoefficients,
        normalizedInequalityRHS,
        normalizedInequalityScaleReal] at hu hl
      norm_num at hu hl
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hnonneg, hrows, hmass⟩ c
    cases c with
    | coordinate j =>
        have hj := hnonneg j
        simp only [normalizedInequalityRelaxedHoldsReal,
          normalizedInequalityCoefficients,
          normalizedInequalityRHS,
          normalizedInequalityScaleReal]
        rw [coordinate_sum_real]
        norm_num
        linarith
    | rowUpper row =>
        have hr := (abs_le.mp (hrows row)).2
        change (∑ j : Fin n, C row j * y j) - d row ≤
          ε * ∑ j : Fin n, |C row j| at hr
        change (∑ j : Fin n, C row j * y j) ≤
          d row + ε * (∑ j : Fin n, |C row j|)
        linarith
    | rowLower row =>
        have hr := (abs_le.mp (hrows row)).1
        change -(ε * ∑ j : Fin n, |C row j|) ≤
          (∑ j : Fin n, C row j * y j) - d row at hr
        change (∑ j : Fin n,
          ((-rationalMatrixClearedCoefficients A b row j : ℤ) : ℝ) *
            y j) ≤
          (-rationalMatrixClearedRHS A b row : ℤ) +
            ε * (∑ j : Fin n, |C row j|)
        rw [rowLower_sum_real]
        simp only [Int.cast_neg]
        linarith
    | massUpper =>
        have hm := (abs_le.mp hmass).2
        change (∑ j : Fin n, y j) - 1 ≤ (n : ℝ) * ε at hm
        simp only [normalizedInequalityRelaxedHoldsReal,
          normalizedInequalityCoefficients,
          normalizedInequalityRHS,
          normalizedInequalityScaleReal]
        norm_num
        linarith
    | massLower =>
        have hm := (abs_le.mp hmass).1
        change -((n : ℝ) * ε) ≤
          (∑ j : Fin n, y j) - 1 at hm
        simp only [normalizedInequalityRelaxedHoldsReal,
          normalizedInequalityCoefficients,
          normalizedInequalityRHS,
          normalizedInequalityScaleReal]
        norm_num
        linarith

/-- Exact rational feasibility is equivalent to real feasibility of
the finite named integer inequalities at half the input gap. -/
theorem rationalNormalizedFeasible_iff_realInequalitiesHalfGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) ↔
      ∃ y : Fin n → ℝ,
        ∀ c : NormalizedInequality m n,
          normalizedInequalityRelaxedHoldsReal
            A b
            ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)
            y c := by
  rw [rationalNormalizedFeasible_iff_realHalfGap]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y,
      (normalizedInequalityRelaxedHoldsReal_all_iff
        A b _ y).mpr hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y,
      (normalizedInequalityRelaxedHoldsReal_all_iff
        A b _ y).mp hy⟩

end SymPlGH.Core
