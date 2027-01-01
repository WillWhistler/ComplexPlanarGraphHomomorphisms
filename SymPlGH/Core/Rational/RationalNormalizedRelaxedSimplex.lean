module

public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import SymPlGH.Core.NormalizedEqualityRelaxation

/-!
# From relaxed normalized coordinates to a probability vector

Adding the relaxation tolerance to every coordinate makes a relaxed
point nonnegative. Dividing by the resulting mass gives an exact
rational probability vector. Its normalization denominator lies
between one and an explicit upper bound.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- Shift every coordinate by the relaxation tolerance and compute
the new total mass. -/
def rationalRelaxedShiftMass
    {n : ℕ} (ε : ℚ) (y : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (y j + ε)

/-- The shifted mass is the sum of the coordinates plus `n ε`. -/
theorem rationalRelaxedShiftMass_eq
    {n : ℕ} (ε : ℚ) (y : Fin n → ℚ) :
    rationalRelaxedShiftMass ε y =
      (∑ j : Fin n, y j) + (n : ℚ) * ε := by
  simp [rationalRelaxedShiftMass, Finset.sum_add_distrib]

/-- The shifted mass of a relaxed point is between one and
`1 + 2nε`. -/
theorem rationalRelaxedShiftMass_bounds
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℚ) (y : Fin n → ℚ)
    (hy : normalizedEqualityRelaxed A b ε y) :
    (1 : ℚ) ≤ rationalRelaxedShiftMass ε y ∧
      rationalRelaxedShiftMass ε y ≤
        1 + 2 * (n : ℚ) * ε := by
  have hmass := abs_le.mp hy.2.2
  rw [rationalRelaxedShiftMass_eq]
  constructor <;> linarith

/-- A normalized relaxed point determines a nonnegative rational
probability vector by shift and renormalization. -/
theorem rationalNormalizedRelaxed_exists_probability
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℚ) (y : Fin n → ℚ)
    (hy : normalizedEqualityRelaxed A b ε y) :
    ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧
      (∑ j : Fin n, x j) = 1 ∧
      (∀ j, x j =
        (y j + ε) / rationalRelaxedShiftMass ε y) ∧
      (1 : ℚ) ≤ rationalRelaxedShiftMass ε y ∧
      rationalRelaxedShiftMass ε y ≤
        1 + 2 * (n : ℚ) * ε := by
  obtain ⟨hTlow, hThigh⟩ :=
    rationalRelaxedShiftMass_bounds A b ε y hy
  let T := rationalRelaxedShiftMass ε y
  have hTpos : 0 < T := by linarith
  let x : Fin n → ℚ := fun j => (y j + ε) / T
  refine ⟨x, ?_, ?_, fun j => rfl, hTlow, hThigh⟩
  · intro j
    exact div_nonneg (by linarith [hy.1 j]) hTpos.le
  · change (∑ j : Fin n, (y j + ε) / T) = 1
    rw [← Finset.sum_div]
    change T / T = 1
    exact div_self hTpos.ne'

/-- The probability vector obtained by shifting and normalizing a
relaxed rational point. -/
def rationalRelaxedProbability
    {n : ℕ} (ε : ℚ) (y : Fin n → ℚ) : Fin n → ℚ :=
  fun j => (y j + ε) / rationalRelaxedShiftMass ε y

/-- One row residual of the shifted probability vector is bounded
by twice the relaxation tolerance times its row budget. -/
theorem rationalRelaxedProbability_rowResidual_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℚ) (y : Fin n → ℚ)
    (hε : 0 ≤ ε)
    (hy : normalizedEqualityRelaxed A b ε y)
    (row : Fin m) :
    |b row - (A *ᵥ rationalRelaxedProbability ε y) row| ≤
      2 * ε *
        ((∑ j : Fin n, |A row j|) +
          (n : ℚ) * |b row|) := by
  let T := rationalRelaxedShiftMass ε y
  let rowSum : ℚ := ∑ j : Fin n, A row j
  let rowAbs : ℚ := ∑ j : Fin n, |A row j|
  have hTlower : (1 : ℚ) ≤ T :=
    (rationalRelaxedShiftMass_bounds A b ε y hy).1
  have hTupper : T ≤ 1 + 2 * (n : ℚ) * ε :=
    (rationalRelaxedShiftMass_bounds A b ε y hy).2
  have hTpos : 0 < T := by linarith
  have hsumAbs : |rowSum| ≤ rowAbs := by
    exact Finset.abs_sum_le_sum_abs _ _
  have hrow : |b row - (A *ᵥ y) row| ≤ ε * rowAbs := by
    simpa only [abs_sub_comm] using hy.2.1 row
  have hAx :
      (A *ᵥ rationalRelaxedProbability ε y) row =
        ((A *ᵥ y) row + ε * rowSum) / T := by
    change (∑ j : Fin n,
      A row j * ((y j + ε) / T)) = _
    calc
      _ = (∑ j : Fin n, A row j * (y j + ε)) / T := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ((A *ᵥ y) row + ε * rowSum) / T := by
        congr 1
        change (∑ j : Fin n, A row j * (y j + ε)) =
          (∑ j : Fin n, A row j * y j) +
            ε * (∑ j : Fin n, A row j)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  let numerator : ℚ :=
    (b row - (A *ᵥ y) row) - ε * rowSum +
      (T - 1) * b row
  have hformula :
      b row -
        (A *ᵥ rationalRelaxedProbability ε y) row =
          numerator / T := by
    rw [hAx]
    dsimp [numerator]
    field_simp
    ring
  have htriangle :
      |numerator| ≤
        |b row - (A *ᵥ y) row| +
          |ε * rowSum| + |(T - 1) * b row| := by
    dsimp [numerator]
    have hfirst :=
      abs_add_le
        ((b row - (A *ᵥ y) row) - ε * rowSum)
        ((T - 1) * b row)
    have hsecond :=
      abs_add_le (b row - (A *ᵥ y) row)
        (-(ε * rowSum))
    simp only [sub_eq_add_neg, abs_neg] at hfirst hsecond ⊢
    linarith
  have hεrow :
      |ε * rowSum| ≤ ε * rowAbs := by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hsumAbs hε
  have hTrow :
      |(T - 1) * b row| ≤
        2 * (n : ℚ) * ε * |b row| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ T - 1)]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (abs_nonneg _)
  have hnum :
      |numerator| ≤
        2 * ε * (rowAbs + (n : ℚ) * |b row|) := by
    nlinarith
  have hboundNonneg :
      0 ≤ 2 * ε * (rowAbs + (n : ℚ) * |b row|) := by
    have hrowAbs : 0 ≤ rowAbs :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    positivity
  have hboundT :
      2 * ε * (rowAbs + (n : ℚ) * |b row|) ≤
        2 * ε * (rowAbs + (n : ℚ) * |b row|) * T := by
    have hprod :=
      mul_nonneg hboundNonneg (sub_nonneg.mpr hTlower)
    nlinarith
  rw [hformula, abs_div, abs_of_pos hTpos]
  apply (div_le_iff₀ hTpos).mpr
  exact hnum.trans hboundT

/-- The total residual of the shifted probability vector is at most
`2ε` times the phase-I row budget. -/
theorem rationalRelaxedProbability_totalResidual_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℚ) (y : Fin n → ℚ)
    (hε : 0 ≤ ε)
    (hy : normalizedEqualityRelaxed A b ε y) :
    (∑ row : Fin m,
      |b row - (A *ᵥ rationalRelaxedProbability ε y) row|) ≤
        2 * ε * rationalPhaseIRowBudget A b := by
  calc
    _ ≤ ∑ row : Fin m,
        (2 * ε *
          ((∑ j : Fin n, |A row j|) +
            (n : ℚ) * |b row|)) := by
      apply Finset.sum_le_sum
      intro row _
      exact rationalRelaxedProbability_rowResidual_le
        A b ε y hε hy row
    _ = 2 * ε * rationalPhaseIRowBudget A b := by
      unfold rationalPhaseIRowBudget
      rw [Finset.mul_sum]

/-- A relaxed point at tolerance at most one gives a feasible
phase-I point whose cost is at most half that tolerance. -/
theorem rationalPhaseI_of_relaxed
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℚ) (y : Fin n → ℚ)
    (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hy : normalizedEqualityRelaxed A b ε y) :
    ∃ p : RationalPhaseIPoint m n,
      rationalPhaseIFeasible A b
        (rationalPhaseIMagnifier A b) p ∧
      rationalPhaseICost p ≤ ε / 2 := by
  let x := rationalRelaxedProbability ε y
  obtain ⟨x', hx', hmass', hxEq, _, _⟩ :=
    rationalNormalizedRelaxed_exists_probability A b ε y hy
  have hxeq : x' = x := by
    funext j
    exact hxEq j
  have hx : ∀ j, 0 ≤ x j := by
    simpa only [hxeq] using hx'
  have hmass : (∑ j : Fin n, x j) = 1 := by
    simpa only [hxeq] using hmass'
  let R := rationalPhaseIRowBudget A b
  let M := rationalPhaseIMagnifier A b
  have hR : 0 ≤ R := rationalPhaseIRowBudget_nonneg A b
  have hM : 0 < M := rationalPhaseIMagnifier_pos A b
  have hres :
      (∑ row : Fin m, |b row - (A *ᵥ x) row|) ≤
        2 * ε * R :=
    rationalRelaxedProbability_totalResidual_le
      A b ε y hε hy
  have hεR : ε * R ≤ R := by
    nlinarith [mul_le_mul_of_nonneg_right hεone hR]
  have hbudget :
      (∑ row : Fin m, |b row - (A *ᵥ x) row|) / M ≤
        1 / 2 := by
    apply (div_le_iff₀ hM).mpr
    dsimp [M, rationalPhaseIMagnifier]
    nlinarith
  obtain ⟨p, hp, hcost⟩ :=
    rationalPhaseI_of_boundedResidual
      A b M hM x hx hmass hbudget
  refine ⟨p, hp, ?_⟩
  rw [hcost]
  apply (div_le_iff₀ hM).mpr
  dsimp [M, rationalPhaseIMagnifier]
  nlinarith

end SymPlGH.Core
