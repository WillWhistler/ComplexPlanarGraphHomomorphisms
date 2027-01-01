module

public import SymPlGH.Core.BoundedMonomialRowPowerTable

/-!
# Exact finite convolution for bounded monomial coefficients

Multiplying two sparse polynomials convolves their exponent tables.
This file isolates the exact two-factor formula needed to combine the
row-power factors of a fixed matrix action. Mathlib's generic
`Finsupp` antidiagonal is noncomputable, so a full action-table
compiler needs a separate source-paid finite-coordinate enumerator and
exact field-arithmetic programs for its entries.
-/

@[expose] public section

namespace SymPlGH

variable {C F : Type} [Fintype C] [DecidableEq C] [Field F]

/-- The finite allocation sum for one product coefficient. For each
target exponent, the antidiagonal enumerates exactly the decompositions
into a left and a right exponent. -/
noncomputable def directCoefficientConvolution
    (left right : (C →₀ ℕ) → F) (target : C →₀ ℕ) : F :=
  ∑ split ∈ Finset.HasAntidiagonal.antidiagonal target,
    left split.1 * right split.2

omit [Fintype C] in
/-- If both input tables satisfy their coefficient specifications,
their convolution satisfies the product specification. The statement
exposes just the field-level table data and its laws. -/
theorem directCoefficientConvolution_spec
    (left right : (C →₀ ℕ) → F)
    (p q : MvPolynomial C F)
    (hleft : ∀ s, left s = p.coeff s)
    (hright : ∀ s, right s = q.coeff s)
    (target : C →₀ ℕ) :
    directCoefficientConvolution left right target =
      (p * q).coeff target := by
  simp only [directCoefficientConvolution, hleft, hright]
  exact (MvPolynomial.coeff_mul p q target).symm

end SymPlGH
