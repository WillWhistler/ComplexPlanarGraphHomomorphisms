module

public import SymPlGH.Problem.WheelStochasticPartition
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Uniform block size of a flat nonnegative return

A nonnegative positive semidefinite matrix with common row sum and
equal positive eigenvalues is a scalar times a class-averaging
projection. Its diagonal determines the common size of the classes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.Core
open scoped Matrix BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A Hermitian matrix whose eigenvalues are `0` or `r` satisfies `S² = r S`. -/
theorem square_eq_smul_of_eigenvalues_eq_zero_or
    (S : Matrix I I ℝ) (hS : S.IsHermitian) (r : ℝ)
    (hval : ∀ i, hS.eigenvalues i = 0 ∨ hS.eigenvalues i = r) :
    S * S = r • S := by
  let C := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) (star hS.eigenvectorUnitary)
  have hdiag : C S = Matrix.diagonal hS.eigenvalues :=
    hS.conjStarAlgAut_star_eigenvectorUnitary
  apply C.injective
  change C (S * S) = C (r • S)
  rw [map_mul, map_smul, hdiag, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    rcases hval i with h | h <;> simp [h, Matrix.smul_apply, smul_eq_mul]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply]

end SymPlGH.TwoSorted
