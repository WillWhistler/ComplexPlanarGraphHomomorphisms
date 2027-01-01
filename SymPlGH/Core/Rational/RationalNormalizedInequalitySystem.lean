module

public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import SymPlGH.Core.Rational.RationalNormalizedClearedRelaxation

/-!
# Integer inequality form of normalized rational LP

The finite constraint family contains coordinate lower bounds, both
orientations of every cleared equality row, and both orientations of
the mass-one equation. Every coefficient and right-hand side is an
integer.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- The constraint names of a normalized equality system. -/
inductive NormalizedInequality (m n : ℕ) where
  | coordinate (j : Fin n)
  | rowUpper (row : Fin m)
  | rowLower (row : Fin m)
  | massUpper
  | massLower
  deriving DecidableEq

/-- Integer coefficients of the finite inequality presentation. -/
def normalizedInequalityCoefficients
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) :
    Fin n → ℤ :=
  match c with
  | .coordinate j => fun k => if k = j then -1 else 0
  | .rowUpper row => rationalMatrixClearedCoefficients A b row
  | .rowLower row => fun j =>
      -rationalMatrixClearedCoefficients A b row j
  | .massUpper => fun _ => 1
  | .massLower => fun _ => -1

/-- Integer right-hand side of one normalized inequality. -/
def normalizedInequalityRHS
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) : ℤ :=
  match c with
  | .coordinate _ => 0
  | .rowUpper row => rationalMatrixClearedRHS A b row
  | .rowLower row => -rationalMatrixClearedRHS A b row
  | .massUpper => 1
  | .massLower => -1

/-- The relaxation scale of each integer inequality. -/
def normalizedInequalityScale
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n) : ℚ :=
  match c with
  | .coordinate _ => 1
  | .rowUpper row | .rowLower row =>
      ∑ j : Fin n,
        |(rationalMatrixClearedCoefficients A b row j : ℚ)|
  | .massUpper | .massLower => n

end SymPlGH.Core
