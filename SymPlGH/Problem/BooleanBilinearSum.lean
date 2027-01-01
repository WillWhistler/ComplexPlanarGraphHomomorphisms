module

public import Mathlib

/-!
# A Boolean bilinear partition sum

The four-state padding factor has a bilinear sign
interaction. Summing one coordinate of that interaction gives the
cardinality of a linear kernel. These lemmas do not use planarity.
-/

@[expose] public section

namespace SymPlGH.BooleanBilinear

open scoped Classical BigOperators

/-- The rational sign character of `ZMod 2`. -/
def sign (bit : ZMod 2) : ℚ := if bit = 0 then 1 else -1

/-- The sign of zero is one. -/
@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]

private theorem bit_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : a.val = 0 ∨ a.val = 1 := by
    have hlt := a.val_lt
    omega
  rcases h with h | h
  · left
    rw [← ZMod.natCast_zmod_val a, h]
    rfl
  · right
    rw [← ZMod.natCast_zmod_val a, h]
    rfl

/-- The sum of `sign (x a)` over `x` in `ZMod 2` is `2` when `a = 0` and `0` otherwise. -/
theorem sum_sign_mul (a : ZMod 2) :
    (∑ x : ZMod 2, sign (x * a)) =
      if a = 0 then (2 : ℚ) else 0 := by
  have h : (∑ x : ZMod 2, sign (x * a)) =
      ∑ x : Fin 2, sign ((ZMod.finEquiv 2 x) * a) := by
    apply Fintype.sum_equiv (ZMod.finEquiv 2).toEquiv
    intro x
    rfl
  rw [h, Fin.sum_univ_two]
  rw [show (ZMod.finEquiv 2 0 : ZMod 2) = 0 by rfl,
    show (ZMod.finEquiv 2 1 : ZMod 2) = 1 by rfl]
  rcases bit_zero_or_one a with rfl | rfl <;> norm_num [sign]

end SymPlGH.BooleanBilinear
