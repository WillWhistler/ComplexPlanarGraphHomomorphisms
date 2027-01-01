module

public import SymPlGH.Complexity.Structured.RationalCenteredCutProgram
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import Mathlib.Tactic

/-!
# Typed real meaning of a central cut

The printed hyperplane passes through the supplied rational center.
If the old rational cut strictly rejects that center and contains a
real feasible point, the printed central cut also contains it.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- A typed rational row is re-bounded by its exact finite dot product
at the supplied center. -/
theorem rationalCenteredCutProgram_finite
    {n : ℕ} (coefficients : Fin n → ℚ)
    (rhs : ℚ) (center : Fin n → ℚ) :
    rationalCenteredCutProgram.run
        ((List.ofFn coefficients, rhs),
          List.ofFn center) =
      (List.ofFn coefficients,
        ∑ j : Fin n,
          coefficients j * center j) := by
  rw [rationalCenteredCutProgram_run,
    rationalDotProductProgram_finite]

/-- The center lies on the printed central-cut hyperplane. -/
theorem rationalCenteredCutProgram_center_eq
    {n : ℕ} (coefficients : Fin n → ℚ)
    (rhs : ℚ) (center : Fin n → ℚ) :
    let cut := rationalCenteredCutProgram.run
      ((List.ofFn coefficients, rhs), List.ofFn center)
    (∑ j : Fin n,
      cut.1[j.val]?.getD 0 * center j) = cut.2 := by
  rw [rationalCenteredCutProgram_finite]
  simp

/-- A valid strict rational cut yields a central cut containing every
real point satisfying its old inequality. -/
theorem rationalCenteredCutProgram_validReal
    {n : ℕ} (coefficients : Fin n → ℚ)
    (rhs : ℚ) (center : Fin n → ℚ)
    (point : Fin n → ℝ)
    (hpoint :
      (∑ j : Fin n,
        (coefficients j : ℝ) * point j) ≤ (rhs : ℝ))
    (hstrict :
      rhs < ∑ j : Fin n,
        coefficients j * center j) :
    let cut := rationalCenteredCutProgram.run
      ((List.ofFn coefficients, rhs), List.ofFn center)
    (∑ j : Fin n,
      ((cut.1[j.val]?.getD 0 : ℚ) : ℝ) * point j) ≤
        (cut.2 : ℝ) := by
  rw [rationalCenteredCutProgram_finite]
  have hentry (j : Fin n) :
      ((List.ofFn coefficients)[j.val]?.getD 0 : ℝ) =
        (coefficients j : ℝ) := by
    simp
  change (∑ j : Fin n,
      ((List.ofFn coefficients)[j.val]?.getD 0 : ℝ) *
        point j) ≤
      ((∑ j : Fin n,
        coefficients j * center j : ℚ) : ℝ)
  have hcast :
      (rhs : ℝ) <
        (∑ j : Fin n,
          (coefficients j : ℝ) * (center j : ℝ)) := by
    exact_mod_cast hstrict
  simp only [hentry, Rat.cast_sum, Rat.cast_mul]
  linarith

end SymPlGH.Bridge
