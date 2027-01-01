module

public import Mathlib.Tactic

/-!
# Characteristic tests for the degree-three binary orbit

These are the characteristic coefficients and cyclic-starter factors
of Gadgets 4, 7 and 9 in Kowalczyk's Theorem 14. The coefficients C
and D are stated after removing one and three factors of X - 1.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

variable {R : Type*} [CommRing R]

/-- The polynomial `-(x + y + 1)`. -/
def b4 (x y : R) : R := -(x + y + 1)
/-- The polynomial `x² + x + y`. -/
def c4 (x y : R) : R := x ^ 2 + x + y
/-- The polynomial `-x`. -/
def d4 (x : R) : R := -x

/-- The linear coefficient of the characteristic test of Gadget 7. -/
def b7 (x y : R) : R := -(-2 * x ^ 3 + 4 * x ^ 2 + 2 * x * y + 2 * x + y ^ 2 + 2 * y)

/-- The quadratic coefficient of the characteristic test of Gadget 7. -/
def c7 (x y : R) : R :=
  x ^ 5 - 4 * x ^ 4 - x ^ 3 * y + 6 * x ^ 3 + 7 * x ^ 2 * y + 4 * x ^ 2 +
    4 * x * y ^ 2 + 5 * x * y + x + y ^ 3 + 2 * y ^ 2 + y

/-- The constant coefficient of the characteristic test of Gadget 7. -/
def d7 (x y : R) : R :=
  -(2 * x + y) * (x ^ 4 - x ^ 3 + x ^ 2 * y + 3 * x ^ 2 + 2 * x * y + x + y ^ 2 + y)

/-- The polynomial `(x² + x + y)(x + y + 1)`. -/
def cyclic7 (x y : R) : R := (x ^ 2 + x + y) * (x + y + 1)

/-- The coefficient of the displayed M₉. The squared sum contributes
the cross term 2 X³, which must be removed inside the negative trace. -/
def b9 (x y : R) : R := -(-2 * x ^ 3 + 3 * x ^ 2 + x * y + 2 * x + y ^ 2 + 3 * y + 1)

/-- The quadratic coefficient of the characteristic test of Gadget 9. -/
def c9 (x y : R) : R :=
  x ^ 5 - 3 * x ^ 4 - 2 * x ^ 3 * y - x ^ 3 + 4 * x ^ 2 * y + 7 * x ^ 2 +
    2 * x * y ^ 2 + 6 * x * y + 4 * x + y ^ 3 + 4 * y ^ 2 + 4 * y

/-- The constant coefficient of the characteristic test of Gadget 9. -/
def d9 (x y : R) : R :=
  -(x + y + 1) * (x ^ 4 - 2 * x ^ 3 + x ^ 2 + 2 * x * y + 4 * x + y ^ 2 + 2 * y)

/-- The polynomial `(x + 1)(y + 2)`. -/
def cyclic9 (x y : R) : R := (x + 1) * (y + 2)

/-- The characteristic test `d (c³ - b³ d)` of Gadget 4. -/
def test4 (x y : R) : R := d4 x * (c4 x y ^ 3 - b4 x y ^ 3 * d4 x)
/-- The characteristic test of Gadget 7. -/
def test7 (x y : R) : R := d7 x y * (c7 x y ^ 3 - b7 x y ^ 3 * d7 x y) * cyclic7 x y
/-- The characteristic test of Gadget 9. -/
def test9 (x y : R) : R := d9 x y * (c9 x y ^ 3 - b9 x y ^ 3 * d9 x y) * cyclic9 x y

/-- The polynomial `t (t + 1)(t³ + 1)`. -/
def curve (t : R) : R := t * (t + 1) * (t ^ 3 + 1)

/-- The fourth test coefficients satisfy `c4 ^ 3 - b4 ^ 3 * d4 x = (x ^ 2 + x + y) ^ 3 - x * (x + y
    + 1) ^ 3`. -/
theorem test4_contrast (x y : R) :
    c4 x y ^ 3 - b4 x y ^ 3 * d4 x = (x ^ 2 + x + y) ^ 3 - x * (x + y + 1) ^ 3 := by
  unfold b4 c4 d4
  ring

end SymPlGH.Bridge.KowalczykCubic
