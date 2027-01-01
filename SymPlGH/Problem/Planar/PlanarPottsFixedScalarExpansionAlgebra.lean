module

public import SymPlGH.Problem.Planar.PlanarPottsFixedFieldPoint
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Field algebra for fixed-scalar Potts expansions

This is the algebraic interface used by the generic stretch/thickening
case of Jaeger–Vertigan–Welsh interpolation. It concerns a fixed
nonzero Potts point and supplies no graph writer or hardness theorem.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {K : Type*} [Field K]

/-- A nonzero, non-torsion field element has distinct natural powers. -/
theorem pottsScalarPowers_injective (z : K)
    (hz : z ≠ 0) (hfinite : ¬ IsOfFinOrder z) :
    Function.Injective (fun r : ℕ => z ^ r) := by
  intro r s hrs
  have helper : ∀ a b : ℕ, a ≤ b → z ^ a = z ^ b → a = b := by
    intro a b hab hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hkpow : z ^ k = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero a hz)
      calc
        z ^ a * z ^ k = z ^ (a + k) := (pow_add z a k).symm
        _ = z ^ a := hp.symm
        _ = z ^ a * 1 := by simp
    have hkzero : k = 0 := by
      by_contra hk
      exact hfinite ((isOfFinOrder_iff_pow_eq_one).2
        ⟨k, Nat.pos_of_ne_zero hk, hkpow⟩)
    simp [hkzero]
  by_cases hle : r ≤ s
  · exact helper r s hle hrs
  · exact (helper s r (Nat.le_of_not_ge hle) hrs.symm).symm

end SymPlGH.Problem
