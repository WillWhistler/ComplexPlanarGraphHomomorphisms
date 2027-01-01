module

public import SymPlGH.Problem.Binary.BinaryGramPositive

/-!
# Saturation from a flat power Gram

The uniform modulus and support count bound every powered overlap.
The squared Gram attains the square of that bound on its live
diagonal. Uniform positive row masses and flatness force every
overlap to attain the bound or vanish.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical ComplexConjugate Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Torsion ratios make the positive part of a nonnegative unary
constant. The zero unary may use any positive constant. -/
theorem exists_positive_mass_of_torsionRatios {A : Type*} (f : A → ℝ)
    (nonnegative : ∀ i, 0 ≤ f i)
    (torsion : ∀ i j, f i ≠ 0 → f j ≠ 0 → IsOfFinOrder (f i / f j)) :
    ∃ c > 0, ∀ i, f i = 0 ∨ f i = c := by
  by_cases live : ∃ j, f j ≠ 0
  · obtain ⟨j, hj⟩ := live
    refine ⟨f j, lt_of_le_of_ne (nonnegative j) (Ne.symm hj), fun i => ?_⟩
    by_cases hi : f i = 0
    · exact Or.inl hi
    · have h := (torsion i j hi hj).eq_one (div_nonneg (nonnegative i) (nonnegative j))
      exact Or.inr ((div_eq_one_iff_eq hj).mp h)
  · push Not at live
    exact ⟨1, zero_lt_one, fun i => Or.inl (live i)⟩

end SymPlGH
