module

public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Complexity.PolynomialBound

/-!
# Exact output size of a fixed planar Holant palette

For `e` edges and `m` vertex rows, `Presentation.coordinateBound_holant`
uses one denominator `D^(m+1)` for every assignment term and bounds the
sum's coordinate numerators by `d^e * B * (dimension * B)^m`, where
`D` and `B` depend only on the fixed palette and field presentation.
The resulting binary length is linear in `e + m`.

`Presentation.answerLength_le_affine` packages that calculation for the
statement's alphabet encoding. The official Boolean encodings multiply
both input and output lengths by three. This module records the
polynomial output-size certificate for the exact oracle function used
by structured reductions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

/-- The official fixed-presentation Holant oracle has affine encoded
output growth, regardless of whether it has a polynomial-time
evaluation algorithm. -/
theorem planarHolantTarget_polynomialOutputSize
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeInputBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget P) := by
  let bound : Polynomial ℕ :=
    Polynomial.C (3 * P.answerLengthConstant) +
      Polynomial.C P.answerLengthSlope * Polynomial.X
  apply PolynomialOutputSize.of_polynomial_bound bound
  intro query
  have hlength := P.answerLength_le_affine query
  have hscaled := Nat.mul_le_mul_left 3 hlength
  simpa only [bound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X,
    planeInputBitEncoding, valueBitEncoding,
    bitizedEncoding_size, planarHolantTarget,
    mul_add, mul_assoc, mul_comm, mul_left_comm]
    using hscaled

end SymPlGH.Bridge
