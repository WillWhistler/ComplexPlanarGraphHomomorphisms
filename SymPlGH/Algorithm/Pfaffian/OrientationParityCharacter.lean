module

public import SymPlGH.Algorithm.Pfaffian.OddFaceOrientation
public import SymPlGH.Algorithm.Pfaffian.MatchingReorientation
public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# From face parity bits to Pfaffian orientation characters

The face-incidence solver uses `ZMod 2`; edge reorientation uses `Bool`.
The canonical conversion preserves each bit. The sign character of a
selected edge set is the multiplicative image of its summed flip bits.
This is the algebraic interface between face parity equations and the
relative matching-sign equations.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

/-- Interpret one mod-two flip bit as a Boolean edge reversal. -/
def zmod2FlipBool (bit : ZMod 2) : Bool := bit.val == 1

/-- Interpret a Boolean reversal as a mod-two bit. -/
def boolFlipBit (bit : Bool) : ZMod 2 := if bit then 1 else 0

/-- The bit `false` is `0` in `ZMod 2`. -/
@[simp] theorem boolFlipBit_false : boolFlipBit false = 0 := rfl
/-- The flip bit of `true` is `1`. -/
@[simp] theorem boolFlipBit_true : boolFlipBit true = 1 := rfl

/-- Converting a `ZMod 2` bit to a Boolean and back gives the bit. -/
@[simp] theorem boolFlipBit_zmod2FlipBool (bit : ZMod 2) :
    boolFlipBit (zmod2FlipBool bit) = bit := by
  fin_cases bit <;> rfl

/-- Converting a Boolean to a `ZMod 2` bit and back gives the Boolean. -/
@[simp] theorem zmod2FlipBool_boolFlipBit (bit : Bool) :
    zmod2FlipBool (boolFlipBit bit) = bit := by
  cases bit <;> decide

/-- The sign corresponding to one parity bit. Mathlib's `ZMod 2`
power action on integer units makes this map multiplicative under
addition of bits. -/
def paritySign (bit : ZMod 2) : ℤ :=
  (((-1 : ℤˣ) ^ bit : ℤˣ) : ℤ)

/-- The parity sign of `0` is `1`. -/
@[simp] theorem paritySign_zero : paritySign 0 = 1 := by
  simp [paritySign]

/-- The sign of the odd parity is `-1`. -/
@[simp] theorem paritySign_one : paritySign 1 = -1 := by
  simp [paritySign]

/-- The parity sign is a homomorphism from `ZMod 2` to signs. -/
theorem paritySign_add (first second : ZMod 2) :
    paritySign (first + second) =
      paritySign first * paritySign second := by
  simp only [paritySign, uzpow_add, Units.val_mul]

/-- The parity sign of a sum is the product of the parity signs. -/
theorem paritySign_finset_sum
    {E : Type*} [DecidableEq E]
    (selected : Finset E) (bit : E → ZMod 2) :
    paritySign (∑ row ∈ selected, bit row) =
      ∏ row ∈ selected, paritySign (bit row) := by
  classical
  induction selected using Finset.induction with
  | empty => simp
  | @insert row rest hnot ih =>
      simp [hnot, paritySign_add, ih]

end
end SymPlGH.Algorithm.Pfaffian
