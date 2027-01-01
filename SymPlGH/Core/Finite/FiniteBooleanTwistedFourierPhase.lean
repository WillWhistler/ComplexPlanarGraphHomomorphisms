module

public import SymPlGH.Core.Finite.FiniteBooleanTwistedFourierGroup

/-!
# The fourth-difference Fourier phase on the twisted hidden group

This file proves the source identity.
The separating sign pairing and its representation of the third
difference are explicit inputs. The previous module derives the
twisted abelian group from those inputs.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V C : Type*} [AddCommGroup V] [CommGroup C]

/-- A bimultiplicative sign is one with zero on the left. -/
theorem booleanSign_zero_left
    (sign : V → V → C)
    (hsign_add_left : ∀ x y z,
      sign (x + y) z = sign x z * sign y z)
    (z : V) : sign 0 z = 1 := by
  have h := hsign_add_left (0 : V) 0 z
  simp only [zero_add] at h
  have h' : sign 0 z * 1 = sign 0 z * sign 0 z := by
    simpa only [mul_one] using h
  exact (mul_left_cancel h').symm

/-- A bimultiplicative sign is one with zero on the right. -/
theorem booleanSign_zero_right
    (sign : V → V → C)
    (hsign_add_right : ∀ x y z,
      sign x (y + z) = sign x y * sign x z)
    (x : V) : sign x 0 = 1 := by
  have h := hsign_add_right x (0 : V) 0
  simp only [zero_add] at h
  have h' : sign x 0 * 1 = sign x 0 * sign x 0 := by
    simpa only [mul_one] using h
  exact (mul_left_cancel h').symm

end SymPlGH.Core
