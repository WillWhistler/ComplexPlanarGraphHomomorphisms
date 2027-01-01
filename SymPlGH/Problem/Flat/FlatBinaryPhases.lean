module

public import SymPlGH.Problem.Flat.FlatMassGram
public import SymPlGH.Problem.Flat.FlatPowerSums
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic
public import SymPlGH.Core.Finite.FiniteUniformTorsionExponent
/-!
# Entry torsion from saturated row Grams

A flat nonnegative modulus Gram identifies the support rectangles.
Saturated power Grams give torsion cross ratios in each rectangle.
The row and column power unaries compare phases within and across
the rectangles.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical ComplexConjugate Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The squared moduli used to measure the support and the mass of
each row and column. -/
noncomputable def binaryModulusSquare (B : Matrix X Y ℂ) : Matrix X Y ℝ :=
  Matrix.of fun x y => ‖B x y‖ ^ 2

/-- Inner products of the positive entrywise powers of the rows. -/
noncomputable def binaryPoweredRowGram (B : Matrix X Y ℂ) (n : ℕ) : Matrix X X ℂ :=
  Matrix.of fun x x' => ∑ y, (B x y * conj (B x' y)) ^ n

end SymPlGH
