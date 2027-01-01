module

public import SymPlGH.Bridge.Rational.RationalDyadicFloorFinite
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Statement.RationalHeight
public import Mathlib.Tactic

/-!
# Bit length of a dyadic floor from a real magnitude bound

The source rational may have a large denominator. The printed floor
has denominator dividing a power of two, and its numerator is bounded
by the real magnitude times that power. Thus its canonical encoded
size depends only on the magnitude bound and printed precision.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A dyadic floor of a rational of magnitude at most `B` has
canonical height at most `(B+1)·2^p`. -/
theorem rationalDyadicFloorProgram_height_le
    (value : ℚ) (precision : List ℕ)
    (B : ℕ) (hvalue : |value| ≤ B) :
    ratHeight
        (rationalDyadicFloorProgram.run
          (value, precision)) ≤
      (B + 1) * 2 ^ precision.length := by
  let power : ℕ := 2 ^ precision.length
  let floorValue : ℤ :=
    ⌊value * (power : ℚ)⌋
  have hpower : 0 < power := by
    dsimp [power]
    positivity
  have habs := abs_le.mp hvalue
  have hpowerQ : (0 : ℚ) ≤ (power : ℚ) := by
    exact_mod_cast hpower.le
  have hscaledLower :
      ((-(B * power : ℤ) : ℤ) : ℚ) ≤
        value * (power : ℚ) := by
    push_cast
    simpa only [neg_mul] using
      (mul_le_mul_of_nonneg_right
        habs.1 hpowerQ)
  have hscaledUpper :
      value * (power : ℚ) ≤
        ((B * power : ℤ) : ℚ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right
      habs.2 hpowerQ
  have hfloorLower :
      -(B * power : ℤ) ≤ floorValue := by
    exact Int.le_floor.mpr hscaledLower
  have hfloorUpper :
      floorValue ≤ B * power := by
    have h := Int.floor_mono hscaledUpper
    change floorValue ≤
      ⌊((B * power : ℤ) : ℚ)⌋ at h
    norm_cast at h
  have hfloorAbs :
      floorValue.natAbs ≤ B * power := by
    omega
  have hheight :=
    ratHeight_divInt_le
      floorValue power hpower
  have hformat :
      rationalDyadicFloorProgram.run
          (value, precision) =
        Rat.divInt floorValue (power : ℤ) := by
    rw [rationalDyadicFloorProgram_eq_floor]
    simp [power, floorValue, Rat.divInt_eq_div]
  rw [hformat]
  apply hheight.trans
  apply max_le
  · exact hfloorAbs.trans (by
      simpa only [Nat.succ_mul] using
        (Nat.le_add_right (B * power) power))
  · have hone : power ≤ (B + 1) * power := by
      calc
        power = 1 * power := by omega
        _ ≤ (B + 1) * power :=
          Nat.mul_le_mul_right power (by omega)
    exact hone

/-- The dyadic floor's canonical rational encoding uses at most
`3(size(B+1)+p)+3` bits. -/
theorem rationalDyadicFloorProgram_bitSize_le
    (value : ℚ) (precision : List ℕ)
    (B : ℕ) (hvalue : |value| ≤ B) :
    ratBitEncoding.size
        (rationalDyadicFloorProgram.run
          (value, precision)) ≤
      3 * (Nat.size (B + 1) +
        precision.length) + 3 := by
  have hheight :=
    rationalDyadicFloorProgram_height_le
      value precision B hvalue
  have hsize :=
    rationalSize_le_heightSize
      (rationalDyadicFloorProgram.run
        (value, precision))
  have hpower :
      (B + 1) * 2 ^ precision.length <
        2 ^ (Nat.size (B + 1) +
          precision.length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.lt_size_self (B + 1))
      (by positivity)
  have hbits :
      Nat.size ((B + 1) *
        2 ^ precision.length) ≤
        Nat.size (B + 1) +
          precision.length :=
    Nat.size_le.mpr hpower
  have hheightSize := Nat.size_le_size hheight
  omega

/-- The same encoding bound can use a magnitude bound on the printed
value. The unrounded source is less than one grid step away. -/
theorem rationalDyadicFloorProgram_bitSize_le_of_output_abs
    (value : ℚ) (precision : List ℕ)
    (B : ℕ)
    (houtput :
      |rationalDyadicFloorProgram.run
          (value, precision)| ≤ B) :
    ratBitEncoding.size
        (rationalDyadicFloorProgram.run
          (value, precision)) ≤
      3 * (Nat.size (B + 2) +
        precision.length) + 3 := by
  let printed :=
    rationalDyadicFloorProgram.run
      (value, precision)
  have hround :=
    rationalDyadicFloorProgram_error
      value precision
  have hstep :
      (1 : ℚ) / 2 ^ precision.length ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    simpa only [one_mul] using
      (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
        (n := precision.length))
  have herr : |value - printed| ≤ 1 := by
    rw [abs_of_nonneg hround.1]
    exact hround.2.le.trans hstep
  have hinput : |value| ≤ B + 1 := by
    calc
      |value| = |printed + (value - printed)| := by
        congr 1
        ring
      _ ≤ |printed| + |value - printed| :=
        abs_add_le _ _
      _ ≤ B + 1 := by
        exact add_le_add houtput herr
  have hbound :=
    rationalDyadicFloorProgram_bitSize_le
      value precision (B + 1)
      (by simpa only [Nat.cast_add,
        Nat.cast_one] using hinput)
  simpa only [Nat.add_assoc] using hbound

end SymPlGH.Bridge
