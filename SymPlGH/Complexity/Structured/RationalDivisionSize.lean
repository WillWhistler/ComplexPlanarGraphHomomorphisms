module

public import SymPlGH.Complexity.Structured.RationalListProduct

/-!
# Binary sizes of one rational quotient

Canonical rational division has an additive height bound, including
Lean's zero-divisor convention. These estimates convert the
determinantal Gaussian ratios to encoded matrix-entry bounds.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Statement

/-- The height bit size of a quotient is at most the sum of the height bit sizes. -/
theorem rationalDiv_heightSize_le
    (left right : ℚ) :
    Nat.size (ratHeight (left / right)) ≤
      Nat.size (ratHeight left) +
        Nat.size (ratHeight right) := by
  have hheight := Nat.size_le_size
    (ratHeight_div_le left right)
  have hmul := natBitEncoding_size_mul_le
    (ratHeight left) (ratHeight right)
  simp only [natBitEncoding_size_eq_natSize] at hmul
  exact hheight.trans hmul

/-- The encoded size of a rational quotient is at most `3 (s + t) + 3`, where `s` and `t` are the
    sizes of the two operands. -/
theorem ratBitEncoding_size_div_le
    (left right : ℚ) :
    ratBitEncoding.size (left / right) ≤
      3 *
        (ratBitEncoding.size left +
          ratBitEncoding.size right) + 3 := by
  have hresult := rationalSize_le_heightSize
    (left / right)
  have hdiv := rationalDiv_heightSize_le left right
  have hleft := heightSize_le_rationalSize left
  have hright := heightSize_le_rationalSize right
  omega

/-- The encoded size of a rational product is at most `3 (s + t) + 3`, where `s` and `t` are the
    sizes of the two factors. -/
theorem ratBitEncoding_size_mul_le
    (left right : ℚ) :
    ratBitEncoding.size (left * right) ≤
      3 *
        (ratBitEncoding.size left +
          ratBitEncoding.size right) + 3 := by
  have hresult := rationalSize_le_heightSize
    (left * right)
  have hmul := rationalMul_heightSize_le left right
  have hleft := heightSize_le_rationalSize left
  have hright := heightSize_le_rationalSize right
  omega

/-- An integer cast to a rational has encoded size `2 s + 2`, where `s` is its integer encoded
    size. -/
theorem ratBitEncoding_size_intCast (value : ℤ) :
    ratBitEncoding.size (value : ℚ) =
      2 * intBitEncoding.size value + 2 := by
  have hOne : (Computability.encodeNat 1).length = 1 := by
    decide
  simp [ratBitEncoding_size, hOne]

/-- A natural number cast to a rational has encoded size `2 s + 4`, where `s` is its natural
    encoded size. -/
theorem ratBitEncoding_size_natCast (value : ℕ) :
    ratBitEncoding.size (value : ℚ) =
      2 * natBitEncoding.size value + 4 := by
  have hOne : (Computability.encodeNat 1).length = 1 := by
    decide
  simp [ratBitEncoding_size, hOne]
  change 2 * ((Computability.encodeNat value).length + 1) =
    2 * (Computability.encodeNat value).length + 2
  omega

/-- For integers `a`, `b` and a natural number `k`, the encoded size of `a / (k b)` is at most `6
    s(a) + 18 s(k) + 18 s(b) + 72`, where `s` denotes encoded size. -/
theorem ratBitEncoding_size_int_div_nat_mul_int
    (numerator denominator : ℤ) (scale : ℕ) :
    ratBitEncoding.size
        ((numerator : ℚ) /
          ((scale : ℚ) * (denominator : ℚ))) ≤
      6 * intBitEncoding.size numerator +
        18 * natBitEncoding.size scale +
        18 * intBitEncoding.size denominator + 72 := by
  have hproduct :=
    ratBitEncoding_size_mul_le
      (scale : ℚ) (denominator : ℚ)
  have hquotient :=
    ratBitEncoding_size_div_le
      (numerator : ℚ)
      ((scale : ℚ) * (denominator : ℚ))
  rw [ratBitEncoding_size_intCast] at hquotient
  rw [ratBitEncoding_size_natCast,
    ratBitEncoding_size_intCast] at hproduct
  omega

end SymPlGH.Complexity.Structured
