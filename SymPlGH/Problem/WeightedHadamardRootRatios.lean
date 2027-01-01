module

public import SymPlGH.Problem.WeightedHadamardKernel
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Root ratios from a flat Hadamard two-path

If every entry of a weighted column kernel is zero or has modulus
the Hadamard order, each row has exactly one nonzero term. Evaluating
one such row on the Hadamard eigenbasis gives the common power of
all row weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Powering by an exponent coprime to the common root order is injective
on that roots-of-unity set. -/
theorem eq_of_coprime_powers_on_roots {K : Type*} [Field K] {x y : K} {exponent order : ℕ}
    (positive : 0 < order) (coprime : exponent.Coprime order)
    (leftRoot : x ^ order = 1) (rightRoot : y ^ order = 1)
    (samePower : x ^ exponent = y ^ exponent) : x = y := by
  have nonzero : y ≠ 0 := by
    intro zero
    rw [zero, zero_pow positive.ne'] at rightRoot
    exact zero_ne_one rightRoot
  have same : (x / y) ^ exponent = 1 := by
    rw [div_pow, samePower, div_self (pow_ne_zero _ nonzero)]
  have root : (x / y) ^ order = 1 := by rw [div_pow, leftRoot, rightRoot, div_one]
  have divides := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one same) (orderOf_dvd_of_pow_eq_one root)
  rw [coprime.gcd_eq_one] at divides
  exact (div_eq_one_iff_eq nonzero).mp (by simpa using orderOf_dvd_iff_pow_eq_one.mp divides)

end SymPlGH.TwoSorted
