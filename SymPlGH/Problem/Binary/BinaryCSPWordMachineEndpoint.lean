module

public import SymPlGH.Problem.Binary.BinaryCSPWordMachineRun
public import SymPlGH.Problem.Binary.BinaryCSPEncodingSize

/-!
# Standard polynomial-time GH-to-binary-CSP query writer

The finite machine prints the exact official query word. Its scan uses one
step per GH input symbol, and its output pass uses one step per query
symbol. The public twelve-fold output bound therefore gives a displayed
linear running-time polynomial.
-/

@[expose] public section

namespace SymPlGH.GHStatement.GHBinaryCSPWordMachine

open Turing
open PlanarCounting.Statement
open SymPlGH.Complexity.TM2Run

/-- The time bound `13 X + 1` of the query writer. -/
noncomputable def writerTimePolynomial : Polynomial ℕ :=
  Polynomial.C 13 * Polynomial.X + 1

/-- The writer time polynomial at `n` is `13 n + 1`. -/
@[simp] theorem writerTimePolynomial_eval (n : ℕ) :
    writerTimePolynomial.eval n = 13 * n + 1 := by
  simp [writerTimePolynomial]

/-- Exact public GH input to exact public binary-CSP query, implemented
by the finite TM2 above with a linear source-paid time bound. -/
noncomputable def writerPolytimeWitness
    {q : ℕ} (P : Presentation q) :
    Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput
      (BinaryPlanarCSP.Statement.encodePlaneInput
        (binaryPresentation P))
      (PlaneGraphInput.toBinaryCSPInput P) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Alphabet
  time := writerTimePolynomial
  outputsFun input := by
    unfold Turing.TM2OutputsInTime
    have run := writeRun input.val
    have hsize := toBinaryCSPInput_encoding_length_le P input
    have htime :
        (encodeGraphCode input.val).length +
          (encodePair encodeUnaryNat
            (encodeList encodeEdgeAsBinaryConstraint)
            (input.val.vertices, input.val.edges)).length + 1 ≤
        writerTimePolynomial.eval
          (encodePlaneGraphInput input).length := by
      rw [← toBinaryCSPInput_encode P input]
      simp only [encodePlaneGraphInput, writerTimePolynomial_eval] at hsize ⊢
      omega
    have bounded := EvalsToInTime.mono run htime
    simpa [encodePlaneGraphInput,
      toBinaryCSPInput_encode P input] using bounded

end SymPlGH.GHStatement.GHBinaryCSPWordMachine
