module

public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Encoding.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Direct coefficients for one bounded matrix row power

For one coordinate of `G * M`, the variable entries of one column of
`M` form a linear polynomial. Raising it to a changing degree has a
direct multinomial coefficient formula. The finite table below uses
bounded exponent vectors, avoiding `MvPolynomial.coeff` in its data.
This is one factor of the full generator action table; multiplying
all coordinate factors needs a separate costed bounded convolution.
-/

@[expose] public section

namespace SymPlGH

variable {F X : Type} [Field F] [Fintype X] [DecidableEq X]

/-- An exact arithmetic formula for one coefficient of a power of a
linear form. The allocation exponent is a finite table, and the
multinomial is an ordinary natural number. -/
def directLinearPowerCoefficient
    (a : X → F) (power : ℕ) (s : X →₀ ℕ) : F :=
  if s.sum (fun _ m => m) = power then
    (s.multinomial : F) * s.prod (fun i m => a i ^ m)
  else 0

omit [DecidableEq X] in
/-- Mathlib's sparse-polynomial coefficient agrees exactly with the
direct multinomial formula. No coefficient lookup occurs in the
right-hand side. -/
theorem coeff_linearForm_pow_eq_direct
    (a : X → F) (power : ℕ) (s : X →₀ ℕ) :
    ((∑ i : X, a i • MvPolynomial.X i) ^ power).coeff s =
      directLinearPowerCoefficient a power s := by
  classical
  exact MvPolynomial.coeff_linearCombination_X_pow_of_fintype
    a s power

/-- Read the bounded row-power coefficients of a fixed matrix `G`.
The exponent bound remains explicit and may be paid for by a unary
source marker list. -/
def directMatrixRowPowerTable
    (G : Matrix X X F) (row : X) (power : ℕ) :
    BoundedMonomialExponent X power → F :=
  fun s =>
    if (∑ column : X, (s.1 column).val) = power then
      (Nat.multinomial Finset.univ
        (fun column : X => (s.1 column).val) : F) *
          ∏ column : X, G row column ^ (s.1 column).val
    else 0

omit [DecidableEq X] in
/-- The table entry is the exact coefficient of the row's linear
polynomial to the indicated power. -/
theorem directMatrixRowPowerTable_eq_coeff
    (G : Matrix X X F) (row : X) (power : ℕ)
    (s : BoundedMonomialExponent X power) :
    directMatrixRowPowerTable G row power s =
      ((∑ column : X,
          G row column • MvPolynomial.X column) ^ power).coeff
        (boundedExponentFinsupp X power s) := by
  rw [coeff_linearForm_pow_eq_direct
    (fun column => G row column) power
    (boundedExponentFinsupp X power s)]
  have hsum :
      (boundedExponentFinsupp X power s).sum (fun _ m => m) =
        ∑ column : X, (s.1 column).val := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp
  have hmultinomial :
      (boundedExponentFinsupp X power s).multinomial =
        Nat.multinomial Finset.univ
          (fun column : X => (s.1 column).val) := by
    rw [Finsupp.multinomial_eq_of_support_subset
      (Finset.subset_univ _)]
    congr 1
  have hprod :
      (boundedExponentFinsupp X power s).prod
          (fun column m => G row column ^ m) =
        ∏ column : X, G row column ^ (s.1 column).val := by
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp
  simp only [directMatrixRowPowerTable,
    directLinearPowerCoefficient, hsum, hmultinomial, hprod]

/-- A full left-matrix action coefficient may enumerate allocation
counts for each old row, output column, and intermediate index. At
fixed matrix dimension this is a polynomial-size *candidate grid* in
the source-paid degree. It does not by itself compute the coefficient. -/
def BoundedMatrixAllocation (X : Type) (power : ℕ) :=
  X × X × X → Fin (power + 1)

instance (power : ℕ) : Fintype (BoundedMatrixAllocation X power) := by
  unfold BoundedMatrixAllocation
  infer_instance

end SymPlGH
