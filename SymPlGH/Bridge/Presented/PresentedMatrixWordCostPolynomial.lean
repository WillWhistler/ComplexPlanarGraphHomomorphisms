module

public import SymPlGH.Bridge.Presented.PresentedMatrixWordCostBudget
public import SymPlGH.Complexity.PolynomialBound

/-!
# Uniform polynomial growth of the presented matrix-word cost budget

The explicit budget from encoded finite matrix entries contains the
binary length of the varying matrix dimension. That length is at
most the dimension. This module packages the resulting arithmetic
as a natural-coefficient polynomial, with the presentation and
generator count fixed before the dimension and entry size vary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

/-- The polynomial bound on the presented matrix-word cost. -/
noncomputable def presentedMatrixWordCostPolynomial
    {d : ℕ} (P : Presentation d) (matrixCount : ℕ) :
    Polynomial ℕ :=
  let q := Polynomial.X + 1
  let weightCount := Polynomial.C matrixCount * q ^ 2
  let coefficientBits :=
    Polynomial.C (2 + Nat.size (P.coordinateHeight
      (P.coordinates (1 : P.K)))) +
      Polynomial.C P.dimension *
        (Polynomial.C P.dimension *
          (q + 2 + Polynomial.C (Nat.size P.matrixBasisHeight) +
            Polynomial.C (Nat.size P.structureHeight) + 5) + 4)
  let heightCount := 1 + weightCount *
    Polynomial.C (P.dimension ^ 2) + Polynomial.C P.dimension
  let denominatorBits := 1 + heightCount * coefficientBits
  let numeratorBits := 3 + (heightCount + 1) * coefficientBits
  let factorBits := q + Polynomial.C (Nat.size P.dimension) +
    numeratorBits + 2
  2 * (Polynomial.C P.dimension *
    (3 * (denominatorBits + numeratorBits + factorBits + 3) + 4) + 1)

/-- The explicit field-height budget is bounded by a polynomial in
matrix dimension plus encoded entry length. -/
theorem presentedMatrixWordCostBudget_le_polynomial
    {d : ℕ} (P : Presentation d)
    (matrixCount dimension entryBits : ℕ) :
    presentedMatrixWordCostBudget P matrixCount dimension entryBits ≤
      (presentedMatrixWordCostPolynomial P matrixCount).eval
        (dimension + entryBits) := by
  have hdimension : dimension ≤ dimension + entryBits + 1 := by omega
  have hentry : entryBits ≤ dimension + entryBits + 1 := by omega
  have hsize : Nat.size dimension ≤
      dimension + entryBits + 1 := by
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hdimension
  unfold presentedMatrixWordCostPolynomial
    presentedMatrixWordCostBudget
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  gcongr

/-- For a fixed presentation and finite generator count, one
monomial uniformly majorizes all varying-dimension matrix-word
cost budgets. -/
theorem presentedMatrixWordCostBudget_polynomial
    {d : ℕ} (P : Presentation d) (matrixCount : ℕ) :
    ∃ constant exponent : ℕ,
      ∀ dimension entryBits : ℕ,
        presentedMatrixWordCostBudget P matrixCount
          dimension entryBits ≤
        constant * (dimension + entryBits + 1) ^ exponent := by
  obtain ⟨constant, exponent, hpoly⟩ :=
    polynomial_eval_le_monomial
      (presentedMatrixWordCostPolynomial P matrixCount)
  refine ⟨constant, exponent, ?_⟩
  intro dimension entryBits
  exact (presentedMatrixWordCostBudget_le_polynomial P
    matrixCount dimension entryBits).trans
      (hpoly (dimension + entryBits))

end SymPlGH.Bridge
