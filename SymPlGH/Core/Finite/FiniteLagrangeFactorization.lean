module

public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery

/-!
# Scalar normalization of finite Lagrange basis polynomials

The Lagrange basis is an unnormalized product of linear factors divided
by one product of node differences. This separates coefficient generation
from the single scalar inversion needed for each node.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical BigOperators
open Polynomial

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- The nonzero normalization denominator for one distinct node. -/
noncomputable def lagrangeDifferenceProduct
    (node : Fin n → K) (i : Fin n) : K :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
    (node i - node j)

/-- The polynomial before dividing by its node-difference product. -/
noncomputable def lagrangeLinearFactorProduct
    (node : Fin n → K) (i : Fin n) : K[X] :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
    (X - C (node j))

/-- Factorization of the Lagrange basis into one scalar reciprocal and
an unnormalized product of `X - C node` factors. -/
theorem lagrangeBasis_eq_normalizedLinearFactors
    (node : Fin n → K) (i : Fin n) :
    Lagrange.basis Finset.univ node i =
      C (lagrangeDifferenceProduct node i)⁻¹ *
        lagrangeLinearFactorProduct node i := by
  simp [Lagrange.basis, Lagrange.basisDivisor,
    lagrangeDifferenceProduct, lagrangeLinearFactorProduct,
    Finset.prod_mul_distrib, ← map_prod,
    ← Finset.prod_inv_distrib]

/-- Each inverse-moment coefficient is an unnormalized polynomial
coefficient multiplied by the same scalar reciprocal for that node. -/
theorem lagrangeBasis_coeff_eq_normalizedLinearFactorCoeff
    (node : Fin n → K) (i : Fin n) (k : ℕ) :
    (Lagrange.basis Finset.univ node i).coeff k =
      (lagrangeDifferenceProduct node i)⁻¹ *
        (lagrangeLinearFactorProduct node i).coeff k := by
  rw [lagrangeBasis_eq_normalizedLinearFactors]
  exact Polynomial.coeff_C_mul _

end SymPlGH
