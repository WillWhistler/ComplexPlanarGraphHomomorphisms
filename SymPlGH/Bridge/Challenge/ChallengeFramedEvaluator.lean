module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.ChallengeListReserializer.Run
public import SymPlGH.Bridge.ChallengeListDeserializer.Run
public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Statement.ResponseSize
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# List evaluation under the Boolean framed representation

The generic framed-list machine turns a Boolean-coded single-query evaluator
into a machine for an ordered list of queries. The fixed-field height theorem
supplies its required output-size certificate. The proved word transcoders
convert an actual statement `Γ'` evaluator to this Boolean representation.
The two list-level machines translate the complete query and answer
transcripts to and from the statement's bracketed encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity

/-- A statement evaluator can write the fixed-width Boolean encoding of its
exact answer. The input remains in the statement alphabet; input recoding is
a separate machine obligation. -/
theorem statementEvaluator_bitizedOutput {d : ℕ}
    (P : Presentation d)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePlaneInput P)
        (valueBitEncoding P).encode
        (fun query : PlaneInput P =>
          holant P.palette query.val)) := by
  let bound : Polynomial ℕ :=
    Polynomial.C P.answerLengthConstant +
      Polynomial.C P.answerLengthSlope * Polynomial.X
  have hbound (query : PlaneInput P) :
      (encodeValue P (holant P.palette query.val)).length ≤
        bound.eval (encodePlaneInput P query).length := by
    change (encodeValue P (holant P.palette query.val)).length ≤
      (Polynomial.C P.answerLengthConstant +
        Polynomial.C P.answerLengthSlope * Polynomial.X).eval
          (encodePlaneInput P query).length
    simpa only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using
        P.answerLength_le_affine query
  simpa only [Function.comp_def, id_eq,
    valueBitEncoding] using
    (SymPlGH.Complexity.tm2Polytime_comp_of_output_length
      algorithm
      ⟨AlphabetMachine.bitizeOutputWitness
        (encodeValue P) (encodeValue_injective P)⟩
      bound hbound)

/-- Both alphabet conversions are explicit standard machines, so the
statement's `Γ'` evaluator also runs under the fixed-width Boolean input and
output encodings. -/
theorem statementEvaluator_bitized {d : ℕ}
    (P : Presentation d)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (planeInputBitEncoding P).encode
        (valueBitEncoding P).encode
        (fun query : PlaneInput P =>
          holant P.palette query.val)) := by
  have hinput (query : PlaneInput P) :
      (encodePlaneInput P query).length ≤
        Polynomial.X.eval
          ((planeInputBitEncoding P).encode query).length := by
    simp [planeInputBitEncoding, bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  simpa only [Function.comp_def, id_eq,
    planeInputBitEncoding] using
    (SymPlGH.Complexity.tm2Polytime_comp_of_output_length
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        (encodePlaneInput P) (encodePlaneInput_injective P)⟩
      (statementEvaluator_bitizedOutput P algorithm)
      Polynomial.X hinput)

set_option maxHeartbeats 800000 in
/-- A challenge evaluator and the integrated Boolean `InFP` endpoint are
equivalent for each fixed presentation. Both directions use proved finite
word transcoders and the fixed-field answer-size bound. -/
theorem hasPolynomialTimeAlgorithm_iff_inFP {d : ℕ}
    (P : Presentation d) :
    HasPolynomialTimeAlgorithm P ↔
      InFP (planeInputBitEncoding P) (valueBitEncoding P)
        (fun query : PlaneInput P => holant P.palette query.val) := by
  constructor
  · exact statementEvaluator_bitized P
  · intro bitizedAlgorithm
    have hinput (query : PlaneInput P) :
        ((planeInputBitEncoding P).encode query).length ≤
          (Polynomial.C 3 * Polynomial.X).eval
            (encodePlaneInput P query).length := by
      simp [planeInputBitEncoding, bitizedEncoding_encode,
        encodeAlphabetWord_length]
    have first :
        Nonempty
          (Turing.TM2ComputableInPolyTime
            (encodePlaneInput P)
            (valueBitEncoding P).encode
            (fun query : PlaneInput P =>
              holant P.palette query.val)) := by
      simpa [Function.comp_def, id] using
        (tm2Polytime_comp_of_output_length
          ⟨AlphabetMachine.bitizeOutputWitness
            (encodePlaneInput P) (encodePlaneInput_injective P)⟩
          bitizedAlgorithm
          (Polynomial.C 3 * Polynomial.X) hinput)
    let bound : Polynomial ℕ :=
      Polynomial.C (3 * P.answerLengthConstant) +
        Polynomial.C (3 * P.answerLengthSlope) * Polynomial.X
    have houtput (query : PlaneInput P) :
        ((valueBitEncoding P).encode
          (holant P.palette query.val)).length ≤
            bound.eval (encodePlaneInput P query).length := by
      have h := P.answerLength_le_affine query
      change (encodeAlphabetWord
        (encodeValue P (holant P.palette query.val))).length ≤
          bound.eval (encodePlaneInput P query).length
      rw [encodeAlphabetWord_length]
      simp only [bound, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      simp only [mul_assoc]
      omega
    change Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePlaneInput P) (encodeValue P)
        (fun query : PlaneInput P => holant P.palette query.val))
    simpa [Function.comp_def, id] using
      (tm2Polytime_comp_of_output_length
        first
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          (encodeValue P) (encodeValue_injective P)⟩
        bound houtput)

end SymPlGH.Bridge
