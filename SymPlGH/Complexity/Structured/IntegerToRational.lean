module

public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.Constant
public import Mathlib.Data.Rat.Lemmas

/-!
# Exact integer inclusion in the canonical rational encoding

The binary signed integer is paired with the fixed denominator one.
The normalization machine emits the canonical rational code.
This gives a standard TM2 polynomial-time bridge from signed Gaussian
integer coordinates to the fixed number-field rational-coordinate
encoding.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `value` to `(value : ℚ)`. -/
noncomputable def integerToRational :
    Program ℤ ℚ intBitEncoding ratBitEncoding := by
  let numerator := Program.identity intBitEncoding
  let denominator :=
    constant intBitEncoding natBitEncoding 1
  exact (rationalNormalize.comp
    (numerator.fanout denominator)).transport
      (fun value : ℤ => (value : ℚ))
      (by intro value; simp [numerator,
        denominator, Rat.mkRat_one])

/-- The program casts an integer to a rational number. -/
@[simp] theorem integerToRational_run
    (value : ℤ) :
    integerToRational.run value = (value : ℚ) := rfl

end SymPlGH.Complexity.Structured
