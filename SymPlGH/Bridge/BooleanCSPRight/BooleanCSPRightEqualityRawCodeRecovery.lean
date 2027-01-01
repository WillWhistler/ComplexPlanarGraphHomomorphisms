module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramSourceSamples
public import SymPlGH.Bridge.Gadget.GadgetCanonicalCirclePower
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid recovery after right equality elimination

Each fusion of distinct variables retains one free Boolean slot in
the printed instance. The verifier counts those fusions and the
recovery program divides the exact answer by their power of two.
The unchanged source right rows pay for the exponent.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

/-- Correct one oracle value by a binary exponent capped at the
number of physically present source right rows. -/
noncomputable def rightEqualityRawCodeRecoveryProgram (P : Presentation 2) :
    Program ((RawCode × ℕ) × P.K) P.K
      (prodBitEncoding (prodBitEncoding rawCodeBitEncoding natBitEncoding) (valueBitEncoding P))
      (valueBitEncoding P) := by
  let context := prodBitEncoding rawCodeBitEncoding natBitEncoding
  let params := projectFirst context (valueBitEncoding P)
  let answer := projectSecond context (valueBitEncoding P)
  let source := (projectFirst rawCodeBitEncoding natBitEncoding).comp params
  let count := (projectSecond rawCodeBitEncoding natBitEncoding).comp params
  let markers := (mapFramedList (constant flatRowEncoding unitBitEncoding ())).comp
    (rawCodeRightFlatRowsProgram.comp source)
  let selectedMarkers := (takeFramedList unitBitEncoding).comp (count.fanout markers)
  let power := (domainCirclePowerProgram P).comp selectedMarkers
  let inverse := (bitizedFieldInverseProgram P).comp power
  exact (bitizedFieldMultiplicationProgram P).comp (inverse.fanout answer)

/-- The recovery program divides the answer by `2` to the power of the erasure count, capped at the
    number of right rows. -/
@[simp] theorem rightEqualityRawCodeRecoveryProgram_run
    (P : Presentation 2) (code : RawCode) (count : ℕ) (answer : P.K) :
    (rightEqualityRawCodeRecoveryProgram P).run ((code, count), answer) =
      ((2 : P.K) ^ min count code.right.length)⁻¹ * answer := by
  simp [rightEqualityRawCodeRecoveryProgram]

/-- The number of actual fusions is bounded by the original right
rows, so the capped recovery returns precisely the source value. -/
theorem rightEqualityRawCodeRecoveryProgram_correct
    (P : Presentation 2) (code : RawCode) (count : ℕ) (answer sourceValue : P.K)
    (fits : count ≤ code.right.length) (value : answer = (2 : P.K) ^ count * sourceValue) :
    (rightEqualityRawCodeRecoveryProgram P).run ((code, count), answer) = sourceValue := by
  let : CharZero P.K := algebraRat.charZero P.K
  have nonzero : (2 : P.K) ^ count ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [rightEqualityRawCodeRecoveryProgram_run, min_eq_left fits, value, ← mul_assoc,
    inv_mul_cancel₀ nonzero, one_mul]

end SymPlGH.Bridge
