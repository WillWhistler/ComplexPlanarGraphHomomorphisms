module

public import SymPlGH.Core.Finite.FiniteTotientFibers

/-!
# Roots of unity in bounded-degree fields

The quotient step in finite dense generation calls for a common exponent
of torsion elements in a fixed-dimensional linear group over a number
field. This file proves the cyclotomic arithmetic needed for that step:
the order of a root of unity in a characteristic-zero field of bounded
degree over `ℚ` divides an explicit integer depending only on that degree.

No algebraic-group quotient or smoothness assertion is used here.
-/

@[expose] public section

namespace SymPlGH

/-- A primitive `n`-th root of unity in a number field forces `φ(n)` to be at most the degree. -/
theorem totient_le_finrank_of_isPrimitiveRoot
    {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {μ : K} {n : ℕ} (hμ : IsPrimitiveRoot μ n) (hn : 0 < n) :
    Nat.totient n ≤ Module.finrank ℚ K := by
  rw [← Polynomial.natDegree_cyclotomic n ℚ,
    Polynomial.cyclotomic_eq_minpoly_rat hμ hn]
  exact minpoly.natDegree_le μ

/-- The order of a root of unity in a field of bounded degree divides the common exponent. -/
theorem orderOf_rootOfUnity_dvd_commonExponent
    {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {μ : K} (hμ : IsOfFinOrder μ) :
    orderOf μ ∣ boundedTotientCommonExponent (Module.finrank ℚ K) := by
  exact dvd_boundedTotientCommonExponent hμ.orderOf_pos
    (totient_le_finrank_of_isPrimitiveRoot
      (IsPrimitiveRoot.orderOf μ) hμ.orderOf_pos)

/-- Every root of unity in a number field of degree `n` is killed by the common exponent attached
    to `n`. -/
theorem rootOfUnity_pow_commonExponent_eq_one
    {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {μ : K} (hμ : IsOfFinOrder μ) :
    μ ^ boundedTotientCommonExponent (Module.finrank ℚ K) = 1 := by
  exact (orderOf_dvd_iff_pow_eq_one).mp
    (orderOf_rootOfUnity_dvd_commonExponent hμ)

end SymPlGH
