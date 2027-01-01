module

public import SymPlGH.Problem.TutteDiagonalShiftStepProgram
public import Mathlib.Tactic

/-!
# Polynomial meaning of one physical coefficient-shift step

The Horner client consumes high-to-low coefficients of `p(t)` while
maintaining an ascending vector for `p(1+s)`. Its checked standard-TM2
operation is exactly `A(s) ↦ c + (1+s)A(s)`.
-/

@[expose] public section

namespace SymPlGH.Problem

open Polynomial

/-- Ascending coefficient vector as an integer polynomial. -/
noncomputable def ascendingPolynomial : List ℤ → Polynomial ℤ
  | [] => 0
  | coefficient :: rest =>
      C coefficient + X * ascendingPolynomial rest

/-- The empty coefficient list gives the zero polynomial. -/
@[simp] theorem ascendingPolynomial_nil :
    ascendingPolynomial [] = 0 := rfl

/-- The polynomial of a coefficient list with a head is the head plus `X` times the polynomial of
    the rest. -/
@[simp] theorem ascendingPolynomial_cons
    (coefficient : ℤ) (rest : List ℤ) :
    ascendingPolynomial (coefficient :: rest) =
      C coefficient + X * ascendingPolynomial rest := rfl

/-- The `i`-th coefficient of the polynomial of a list is its `i`-th entry, or 0. -/
theorem ascendingPolynomial_coeff_getD
    (values : List ℤ) (index : ℕ) :
    (ascendingPolynomial values).coeff index =
      values[index]?.getD 0 := by
  induction values generalizing index with
  | nil => simp
  | cons value rest ih =>
      cases index with
      | zero =>
          rw [ascendingPolynomial_cons, coeff_add,
            coeff_X_mul_zero]
          simp
      | succ index =>
          rw [ascendingPolynomial_cons, coeff_add,
            coeff_X_mul, coeff_C_succ, zero_add, ih]
          rfl

end SymPlGH.Problem
