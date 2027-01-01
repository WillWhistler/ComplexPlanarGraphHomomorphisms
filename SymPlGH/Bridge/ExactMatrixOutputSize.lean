module

public import SymPlGH.Problem.PfaffianMatrixEncoding
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import SymPlGH.Problem.DeterminantOutputPolynomial
public import SymPlGH.Problem.MatrixSubmatrixEncodingSize
public import SymPlGH.Bridge.Challenge.ChallengeArithmeticEncoding
public import SymPlGH.Complexity.PolynomialBound

/-!
# Output-size certificates for exact matrix invariants

The statement's alphabet word and the arithmetic machine's Boolean
field word have linearly comparable lengths. Therefore the explicit
fixed-field Pfaffian and determinant bounds supply the exact
`PolynomialOutputSize` certificates needed by variable-size matrix
programs. No time bound is asserted here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity

/-- The bit encoding of a field value is at most twelve times its alphabet length. -/
theorem fieldBitEncoding_size_le_twelve_encodeValue_length
    {d : ℕ} (P : Presentation d) (value : P.K) :
    P.bitEncoding.size value ≤ 12 * (encodeValue P value).length := by
  have h := coordinateRatBitEncoding_size_le_four_valueBitEncoding_size
    P value
  rw [coordinateRatBitEncoding_eq_bitEncoding,
    valueBitEncoding, bitizedEncoding_size] at h
  omega

end SymPlGH.Bridge
