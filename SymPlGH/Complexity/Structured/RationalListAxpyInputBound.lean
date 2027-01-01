module

public import SymPlGH.Complexity.Structured.RationalMatrixMemberSize

/-!
# Source-size bound for one rational row addition

The fixed row-addition machine has one polynomial output bound when
its scalar, source row and target row each fit a common input size.
The product encoding contributes only a fixed linear overhead.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- There is one polynomial bound on the output size of row addition when the scalar and both rows
    each fit a common input size. -/
theorem rationalListAxpyProgram_commonInputBound :
    ∃ constant exponent : ℕ,
      ∀ (scalar : ℚ) (source target : List ℚ)
        (inputSize : ℕ),
      ratBitEncoding.size scalar ≤ inputSize →
      (listBitEncoding ratBitEncoding).size source ≤
        inputSize →
      (listBitEncoding ratBitEncoding).size target ≤
        inputSize →
      (listBitEncoding ratBitEncoding).size
          (rationalListAxpyProgram.run
            ((scalar, source), target)) ≤
        constant * (inputSize + 1) ^ exponent := by
  obtain ⟨constant, exponent, houtput⟩ :=
    rationalListAxpyProgram.outputSize
  refine ⟨constant * 7 ^ exponent, exponent, ?_⟩
  intro scalar source target inputSize hscalar hsource htarget
  let inputEncoding := prodBitEncoding
    (prodBitEncoding ratBitEncoding
      (listBitEncoding ratBitEncoding))
    (listBitEncoding ratBitEncoding)
  have hinput : inputEncoding.size
        ((scalar, source), target) + 1 ≤
      7 * (inputSize + 1) := by
    simp only [inputEncoding, prodBitEncoding_size]
    omega
  have hword := houtput ((scalar, source), target)
  change (listBitEncoding ratBitEncoding).size
      (rationalListAxpyProgram.run
        ((scalar, source), target)) ≤
    constant *
      (inputEncoding.size ((scalar, source), target) + 1) ^
        exponent at hword
  calc
    (listBitEncoding ratBitEncoding).size
        (rationalListAxpyProgram.run
          ((scalar, source), target)) ≤
      constant *
        (inputEncoding.size ((scalar, source), target) + 1) ^
          exponent := hword
    _ ≤ constant * (7 * (inputSize + 1)) ^ exponent :=
      Nat.mul_le_mul_left constant
        (Nat.pow_le_pow_left hinput exponent)
    _ = (constant * 7 ^ exponent) *
          (inputSize + 1) ^ exponent := by
      rw [mul_pow]
      ring

end SymPlGH.Complexity.Structured
