module

public import SymPlGH.Problem.Balanced.BalancedClassProjection
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Opposite-shore support orthogonality

Exchanging the two reference columns conjugates the partial map.
Consequently the same zero product holds when either reference
column is fixed. The adjoint zero products kill off-diagonal
terms of the diagonal cable restriction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate ComplexOrder

variable {I : Type} [Fintype I]

/-- Complex conjugation of the balanced partial map exchanges its two reference columns. -/
theorem balancedPartialMap_swapConj (H : Matrix I I ℂ) (S : Finset I) (a b : I) :
    (balancedPartialMap H S a b).map (starRingEnd ℂ) = balancedPartialMap H S b a := by
  ext i j
  simp only [Matrix.map_apply,starRingEnd_apply,balancedPartialMap,Matrix.smul_apply,smul_eq_mul,
    maskedCorrelation,Matrix.of_apply,star_mul,star_inv₀,star_natCast,star_sum,star_star]
  rw [mul_comm]

private theorem adjoint_mul_eq_zero_of_rangeGrams (X Y : Matrix I I ℂ)
    (zero : (X * Xᴴ) * (Y * Yᴴ) = 0) : Xᴴ * Y = 0 := by
  apply (Matrix.self_mul_conjTranspose_mul_eq_zero X Y).mp
  exact (Matrix.mul_self_mul_conjTranspose_eq_zero Y (X * Xᴴ)).mp zero

namespace BalancedClassSupport

variable {H : Matrix I I ℂ} {S : Finset I} (C : BalancedClassSupport H S)

include C in
/-- Source-orthogonality for two second columns with a common first column. -/
theorem mul_adjoint_rightZero (a : I) {b c : I} (off : b ≠ c) :
    balancedPartialMap H S a b * (balancedPartialMap H S a c)ᴴ = 0 := by
  simpa only [Matrix.conjTranspose_conjTranspose] using adjoint_mul_eq_zero_of_rangeGrams
    (balancedPartialMap H S a b)ᴴ (balancedPartialMap H S a c)ᴴ (by
      simpa only [Matrix.conjTranspose_conjTranspose] using C.sourceOrthogonal a off)

include C in
/-- The diagonal cable sees zero off-diagonal terms with the second
column fixed. -/
theorem mul_adjoint_leftZero (b : I) {a c : I} (off : a ≠ c) :
    balancedPartialMap H S a b * (balancedPartialMap H S c b)ᴴ = 0 := by
  have read := congrArg (fun X : Matrix I I ℂ => X.map (starRingEnd ℂ)) (C.mul_adjoint_rightZero b off)
  simpa only [Matrix.map_mul,Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),
    balancedPartialMap_swapConj,Matrix.map_zero _ (map_zero (starRingEnd ℂ))] using read

end BalancedClassSupport
end SymPlGH.TwoSorted
