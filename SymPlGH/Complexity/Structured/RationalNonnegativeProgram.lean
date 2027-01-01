module

public import SymPlGH.Complexity.Structured.RawRational
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Source-paid nonnegative rational tests

The canonical rational code exposes a signed integer numerator with
positive denominator. Reading the numerator's sign decides `0 ≤ q`.
Mapping that test over a physically framed vector and conjoining the
Boolean row gives a standard-TM2 check of every supplied coordinate.
The finite-vector theorem connects the physical list to the coordinate
inequalities in a normalized LP witness.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNonnegativeProgram.Q := ratBitEncoding
open RationalNonnegativeProgram
abbrev RationalNonnegativeProgram.QL := listBitEncoding Q

private theorem integerSignedMagnitude_sign
    (value : ℤ) :
    (integerSignedMagnitude value).1 = decide (value < 0) := by
  cases value with
  | ofNat n =>
      rw [integerSignedMagnitude_ofNat]
      simp
  | negSucc n =>
      rw [integerSignedMagnitude_negSucc]
      simp

/-- Read the canonical rational numerator's sign. -/
noncomputable def rationalNonnegativeProgram :
    Program ℚ Bool Q boolBitEncoding := by
  let numerator :=
    (projectFirst intBitEncoding natBitEncoding).comp
      rationalPartsProgram
  let sign :=
    (projectFirst boolBitEncoding natBitEncoding).comp
      (integerSignedMagnitudeProgram.comp numerator)
  let negate := ofFiniteDomain boolBitEncoding
    boolBitEncoding Bool.not
  exact negate.comp sign

/-- The program decides whether a rational is nonnegative. -/
@[simp] theorem rationalNonnegativeProgram_run
    (value : ℚ) :
    rationalNonnegativeProgram.run value =
      decide (0 ≤ value) := by
  simp only [rationalNonnegativeProgram, Program.comp_run,
    ofFiniteDomain_run, projectFirst_run, rationalPartsProgram_run,
    integerSignedMagnitudeProgram_run, integerSignedMagnitude_sign]
  by_cases hv : 0 ≤ value
  · have hnot : ¬ value < 0 := not_lt.mpr hv
    simp [hv, hnot]
  · have hlt : value < 0 := lt_of_not_ge hv
    simp [hv, hlt]

/-- Accept exactly when every physically framed rational entry is
nonnegative. The empty list is accepted. -/
noncomputable def rationalAllNonnegativeProgram :
    Program (List ℚ) Bool QL boolBitEncoding :=
  allBoolFramedListProgram.comp
    (mapFramedList rationalNonnegativeProgram)

end SymPlGH.Complexity.Structured
