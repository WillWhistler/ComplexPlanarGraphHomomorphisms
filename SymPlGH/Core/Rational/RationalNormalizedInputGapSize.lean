module

public import SymPlGH.Core.Rational.RationalNormalizedPhaseISourceSize

/-!
# Encoded size of the normalized input gap

The phase-I argument gives a gap whose exponent is polynomial in the
unit-augmented input word. The canonical rational encoding of that gap
also has polynomial size.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Complexity.Structured

/-- The canonical rational encoding of a reciprocal power of two has
size linear in its exponent. -/
theorem ratBitEncoding_size_one_div_two_pow_le (exponent : ℕ) :
    ratBitEncoding.size ((1 : ℚ) / (2 ^ exponent : ℕ)) ≤
      12 * exponent + 39 := by
  have hpower := natBitEncoding_size_pow_le 2 exponent
  have htwo : Nat.size 2 = 2 := by decide
  rw [htwo] at hpower
  have hdivision :=
    ratBitEncoding_size_div_le (1 : ℚ) ((2 ^ exponent : ℕ) : ℚ)
  rw [ratBitEncoding_size_natCast (2 ^ exponent)] at hdivision
  have hone : ratBitEncoding.size (1 : ℚ) = 6 := by decide
  rw [hone] at hdivision
  omega

/-- The rational threshold itself has polynomial encoded size in the
complete unit-augmented original source word. -/
theorem rationalNormalizedInputGap_size_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ratBitEncoding.size (rationalNormalizedInputGap A b) ≤
      256 *
        (16777216 *
          (rationalNormalizedUnitSourceBits A b + 1) ^ 5 + 1) ^ 2 := by
  let P := 16777216 *
    (rationalNormalizedUnitSourceBits A b + 1) ^ 5
  have hsize :=
    ratBitEncoding_size_one_div_two_pow_le
      (8 * (P + 1) ^ 2)
  have hsq : 1 ≤ (P + 1) ^ 2 :=
    Nat.one_le_pow 2 (P + 1) (by omega)
  change ratBitEncoding.size
    ((1 : ℚ) / (2 ^ (8 * (P + 1) ^ 2) : ℕ)) ≤
      256 * (P + 1) ^ 2
  omega

end SymPlGH.Core
