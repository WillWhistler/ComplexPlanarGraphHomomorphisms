module

public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic

/-!
# Exact rational absolute value of a printed integer

The signed-magnitude machine already exposes the natural magnitude of
an integer. Casting that magnitude prints its absolute value as a
canonical rational number.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Print the absolute value of an integer as a canonical rational. -/
noncomputable def integerAbsoluteRationalProgram :
    Program ℤ ℚ intBitEncoding ratBitEncoding :=
  naturalToRational.comp
    ((projectSecond boolBitEncoding natBitEncoding).comp
      integerSignedMagnitudeProgram)

/-- The program sends an integer to its absolute value as a rational number. -/
@[simp] theorem integerAbsoluteRationalProgram_run
    (value : ℤ) :
    integerAbsoluteRationalProgram.run value =
      |(value : ℚ)| := by
  cases value with
  | ofNat n =>
      simp [integerAbsoluteRationalProgram]
  | negSucc n =>
      simp [integerAbsoluteRationalProgram]
      rw [abs_of_nonpos (by linarith :
        (-1 : ℚ) + -(n : ℚ) ≤ 0)]
      ring

end SymPlGH.Complexity.Structured
