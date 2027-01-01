module

public import SymPlGH.Complexity.Structured.RationalPrintedInequalityInfinityProgram
public import Mathlib.Tactic

/-!
# Typed unit-infinity cuts and zero-row certificates

For a finite integer coefficient row, the physical maximum is zero
exactly when all coefficients vanish. Otherwise its positive value
normalizes the row to infinity norm one while preserving rational and
real inequalities. A strictly violated zero row excludes every real
point from the source inequality.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- The scale given by the absolute values of the coefficients. -/
def infinityScale {n : ℕ}
    (coefficients : Fin n → ℤ) : ℚ :=
  (List.ofFn fun j : Fin n =>
    |(coefficients j : ℚ)|).foldl max 0

/-- The physical scale is the maximum of the finite coefficient
absolute values, with initial value zero. -/
theorem rationalPrintedInequalityInfinityScale_ofFn
    {n : ℕ} (coefficients : Fin n → ℤ) :
    rationalPrintedInequalityInfinityScaleProgram.run
        (List.ofFn coefficients) =
      infinityScale coefficients := by
  rw [rationalPrintedInequalityInfinityScaleProgram_run]
  simp [infinityScale, List.map_ofFn,
    Function.comp_def]

/-- The maximum absolute coefficient is nonnegative. -/
theorem rationalPrintedInequalityInfinityScale_nonneg
    {n : ℕ} (coefficients : Fin n → ℤ) :
    0 ≤ infinityScale coefficients := by
  exact rationalFoldlMax_initial_le 0 _

/-- Every coefficient absolute value is bounded by the maximum
computed from the physical row. -/
theorem rationalPrintedInequalityInfinityScale_ge
    {n : ℕ} (coefficients : Fin n → ℤ)
    (j : Fin n) :
    |(coefficients j : ℚ)| ≤
      infinityScale coefficients := by
  exact rationalFoldlMax_entry_le 0 _ _
    (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- Zero scale means precisely that every integer coefficient is
zero, including the zero-dimensional case. -/
theorem rationalPrintedInequalityInfinityScale_eq_zero_iff
    {n : ℕ} (coefficients : Fin n → ℤ) :
    infinityScale coefficients = 0 ↔
      ∀ j, coefficients j = 0 := by
  constructor
  · intro hscale j
    have hle :=
      rationalPrintedInequalityInfinityScale_ge coefficients j
    rw [hscale] at hle
    have habs : (coefficients j : ℚ) = 0 := by
      have hnonneg := abs_nonneg (coefficients j : ℚ)
      exact abs_eq_zero.mp (le_antisymm hle hnonneg)
    exact_mod_cast habs
  · intro hzero
    have hfun :
        (fun j : Fin n => |(coefficients j : ℚ)|) =
          (fun _ => (0 : ℚ)) := by
      funext j
      simp [hzero j]
    have hrep (count : ℕ) :
        (List.replicate count (0 : ℚ)).foldl max 0 = 0 := by
      induction count with
      | zero => rfl
      | succ count ih =>
          simpa [List.replicate_succ,
            List.foldl_cons] using ih
    simpa [infinityScale, hfun] using hrep n

/-- A nonzero finite coefficient row has positive physical scale. -/
theorem rationalPrintedInequalityInfinityScale_pos
    {n : ℕ} (coefficients : Fin n → ℤ)
    (hnotzero : ∃ j, coefficients j ≠ 0) :
    0 < infinityScale coefficients := by
  have hnonneg :=
    rationalPrintedInequalityInfinityScale_nonneg coefficients
  have hne : infinityScale coefficients ≠ 0 := by
    intro hzero
    obtain ⟨j, hj⟩ := hnotzero
    exact hj
      ((rationalPrintedInequalityInfinityScale_eq_zero_iff
        coefficients).mp hzero j)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- The source-paid normalization prints coordinatewise division
when the coefficient row is nonzero. -/
theorem rationalPrintedInequalityInfinityProgram_finite
    {n : ℕ} (coefficients : Fin n → ℤ)
    (rhs : ℚ)
    (hscale : 0 < infinityScale coefficients) :
    rationalPrintedInequalityInfinityProgram.run
        (List.ofFn coefficients, rhs) =
      some
        (List.ofFn (fun j : Fin n =>
          (coefficients j : ℚ) /
            infinityScale coefficients),
          rhs / infinityScale coefficients) := by
  rw [rationalPrintedInequalityInfinityProgram_run]
  simp only [List.map_ofFn, Function.comp_def]
  change
    (if infinityScale coefficients = 0 then none
      else some
        (List.ofFn (fun j : Fin n =>
          (coefficients j : ℚ) /
            infinityScale coefficients),
          rhs / infinityScale coefficients)) = _
  simp [ne_of_gt hscale]

/-- An all-zero finite coefficient row is reported without an
invalid ellipsoid direction. -/
theorem rationalPrintedInequalityInfinityProgram_zero
    {n : ℕ} (coefficients : Fin n → ℤ)
    (rhs : ℚ)
    (hzero : infinityScale coefficients = 0) :
    rationalPrintedInequalityInfinityProgram.run
        (List.ofFn coefficients, rhs) = none := by
  rw [rationalPrintedInequalityInfinityProgram_run]
  simp only [List.map_ofFn, Function.comp_def]
  change
    (if infinityScale coefficients = 0 then none
      else some
        (List.ofFn (fun j : Fin n =>
          (coefficients j : ℚ) /
            infinityScale coefficients),
          rhs / infinityScale coefficients)) = none
  simp [hzero]

/-- The optional normal is absent exactly for an all-zero coefficient
row. -/
theorem rationalPrintedInequalityInfinityProgram_none_iff
    {n : ℕ} (coefficients : Fin n → ℤ)
    (rhs : ℚ) :
    rationalPrintedInequalityInfinityProgram.run
        (List.ofFn coefficients, rhs) = none ↔
      infinityScale coefficients = 0 := by
  constructor
  · intro hnone
    by_contra hne
    have hpos : 0 < infinityScale coefficients := by
      have hnonneg :=
        rationalPrintedInequalityInfinityScale_nonneg
          coefficients
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)
    rw [rationalPrintedInequalityInfinityProgram_finite
      coefficients rhs hpos] at hnone
    contradiction
  · exact rationalPrintedInequalityInfinityProgram_zero
      coefficients rhs

/-- The printed nonzero normal has every coordinate bounded by one
in absolute value and attains one on a coordinate. -/
theorem rationalPrintedInequalityInfinity_unit
    {n : ℕ} (coefficients : Fin n → ℤ)
    (hscale : 0 < infinityScale coefficients) :
    (∀ j : Fin n,
      |(coefficients j : ℚ) /
        infinityScale coefficients| ≤ 1) ∧
    (∃ j : Fin n,
      |(coefficients j : ℚ) /
        infinityScale coefficients| = 1) := by
  constructor
  · intro j
    rw [abs_div, abs_of_pos hscale]
    apply (div_le_iff₀ hscale).2
    simpa only [one_mul] using
      (rationalPrintedInequalityInfinityScale_ge
        coefficients j)
  · obtain ⟨value, hvalue, heq⟩ :=
      rationalListMaximum_attained
        (List.ofFn fun j : Fin n =>
          |(coefficients j : ℚ)|)
        (by
          change 0 < (List.ofFn fun j : Fin n =>
            |(coefficients j : ℚ)|).foldl max 0
          exact hscale)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hvalue
    refine ⟨j, ?_⟩
    rw [abs_div, abs_of_pos hscale]
    change |(coefficients j : ℚ)| =
      infinityScale coefficients at heq
    rw [heq]
    exact div_self (ne_of_gt hscale)

/-- Dividing a nonzero integer row by its positive maximum
preserves the rational weak inequality. -/
theorem rationalPrintedInequalityInfinity_iff
    {n : ℕ} (coefficients : Fin n → ℤ)
    (rhs : ℚ) (y : Fin n → ℚ)
    (hscale : 0 < infinityScale coefficients) :
    (∑ j : Fin n,
      ((coefficients j : ℚ) /
        infinityScale coefficients) * y j) ≤
        rhs / infinityScale coefficients ↔
      (∑ j : Fin n,
        (coefficients j : ℚ) * y j) ≤ rhs := by
  have hsum :
      (∑ j : Fin n,
        ((coefficients j : ℚ) /
          infinityScale coefficients) * y j) =
      (∑ j : Fin n,
        (coefficients j : ℚ) * y j) /
          infinityScale coefficients := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  exact div_le_div_iff_of_pos_right hscale

/-- The same positive division preserves the real weak inequality. -/
theorem rationalPrintedInequalityInfinity_real_iff
    {n : ℕ} (coefficients : Fin n → ℤ)
    (rhs : ℚ) (y : Fin n → ℝ)
    (hscale : 0 < infinityScale coefficients) :
    (∑ j : Fin n,
      (((coefficients j : ℚ) /
        infinityScale coefficients : ℚ) : ℝ) * y j) ≤
        ((rhs / infinityScale coefficients : ℚ) : ℝ) ↔
      (∑ j : Fin n,
        (coefficients j : ℝ) * y j) ≤ (rhs : ℝ) := by
  have hpositive :
      0 < (infinityScale coefficients : ℝ) := by
    exact_mod_cast hscale
  simp only [Rat.cast_div, Rat.cast_intCast]
  have hsum :
      (∑ j : Fin n,
        ((coefficients j : ℝ) /
          (infinityScale coefficients : ℝ)) * y j) =
      (∑ j : Fin n,
        (coefficients j : ℝ) * y j) /
          (infinityScale coefficients : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  exact div_le_div_iff_of_pos_right hpositive

/-- A strictly violated zero-coefficient row excludes every real
point from the unscaled inequality. -/
theorem rationalPrintedInequality_zero_rejection_empty
    {n : ℕ} (coefficients : Fin n → ℤ)
    (rhs : ℚ) (query : Fin n → ℚ)
    (hzero : infinityScale coefficients = 0)
    (hreject : rhs <
      ∑ j : Fin n,
        (coefficients j : ℚ) * query j) :
    ∀ point : Fin n → ℝ,
      ¬ (∑ j : Fin n,
        (coefficients j : ℝ) * point j) ≤ (rhs : ℝ) := by
  have hall :=
    (rationalPrintedInequalityInfinityScale_eq_zero_iff
      coefficients).mp hzero
  intro point hpoint
  simp only [hall, Int.cast_zero, zero_mul,
    Finset.sum_const_zero] at hreject hpoint
  have hrejectReal : (rhs : ℝ) < 0 := by
    exact_mod_cast hreject
  exact (not_lt_of_ge hpoint) hrejectReal

end SymPlGH.Bridge
