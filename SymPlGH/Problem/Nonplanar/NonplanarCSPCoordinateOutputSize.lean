module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPResponseSize
public import SymPlGH.Bridge.Challenge.ChallengeArithmeticEncoding
public import SymPlGH.Complexity.PolynomialBound

/-!
# Coordinate-bit output size for fixed weighted CSP languages

The public answer-length theorem for a fixed language uses the
challenge's bitized value code. Adaptive structured reductions use
the presentation's rational-coordinate code. Their linear comparison
gives a polynomial answer-size certificate for every checked CSP code.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity

/-- A fixed finite weighted language has polynomial exact answer size
in the presentation's rational-coordinate encoding. -/
theorem checkedRawCSP_coordinatePolynomialOutputSize
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PolynomialOutputSize
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      P.bitEncoding
      (fun input : CSP.RawInstance.CheckedInstance
          L.toIndexedArityFamily =>
        (input.val.denoteWeighted L input.property).partitionFunction) := by
  apply PolynomialOutputSize.of_polynomial_bound
    (Polynomial.C (4 * L.answerLengthConstant P) +
      Polynomial.C (4 * L.answerLengthSlope P) * Polynomial.X)
  intro input
  let answer :=
    (input.val.denoteWeighted L input.property).partitionFunction
  have hbridge :
      P.bitEncoding.size answer ≤
        4 * (valueBitEncoding P).size answer := by
    simpa only [coordinateRatBitEncoding_eq_bitEncoding] using
      coordinateRatBitEncoding_size_le_four_valueBitEncoding_size
        P answer
  have hanswer :
      (valueBitEncoding P).size answer ≤
        L.answerLengthConstant P +
          L.answerLengthSlope P *
            CSP.RawInstance.complexityBitEncoding.size input.val :=
    input.val.valueBitEncoding_partition_size_le
      P L input.property
  calc
    P.bitEncoding.size answer ≤
        4 * (valueBitEncoding P).size answer := hbridge
    _ ≤ 4 * (L.answerLengthConstant P +
          L.answerLengthSlope P *
            CSP.RawInstance.complexityBitEncoding.size input.val) :=
      Nat.mul_le_mul_left 4 hanswer
    _ = (Polynomial.C (4 * L.answerLengthConstant P) +
        Polynomial.C (4 * L.answerLengthSlope P) *
          Polynomial.X).eval
          ((CSP.RawInstance.checkedComplexityBitEncoding
            L.toIndexedArityFamily).size input) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X,
        CSP.RawInstance.checkedComplexityBitEncoding_size]
      ring
  all_goals exact le_refl _

end SymPlGH.Problem
