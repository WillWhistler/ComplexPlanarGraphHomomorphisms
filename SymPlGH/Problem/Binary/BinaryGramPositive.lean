module

public import SymPlGH.Problem.Flat.FlatBinaryPhases
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Positivity of the power-Gram modulus square

The complex row Gram and its transpose are positive semidefinite.
Their Schur product is the real modulus square, whose positivity
also holds over real vectors.
-/

@[expose] public section

namespace SymPlGH

open scoped ComplexConjugate ComplexOrder Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The real entrywise squared norm of a powered row Gram. -/
noncomputable def binaryPoweredGramSquare (B : Matrix X Y ℂ) (n : ℕ) : Matrix X X ℝ :=
  Matrix.of fun x y => ‖binaryPoweredRowGram B n x y‖ ^ 2

end SymPlGH
