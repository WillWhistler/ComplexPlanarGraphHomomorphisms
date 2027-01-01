module

public import SymPlGH.Problem.AdaptivePublicToStructuredPrograms

/-!
# Transcript cost of the public-to-structured GH adapter

The public option parser bounds the framed query batch. The public adaptive
input parser bounds the fixed-field framed history by a polynomial in its
public pair word, which is paid for by the source word and the public answer
history. Both bounds are uniform in the input and adaptive round.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

private theorem ghAdaptiveInput_length
    (F : ExactFieldPresentation)
    (pair : List Bool × List (List F.K)) :
    (encodeAdaptiveInput (encodeValue F) pair).length =
      pair.1.length +
        (encodeList (encodeList (encodeValue F)) pair.2).length + 3 := by
  simp only [encodeAdaptiveInput, encodePair, encodeBits,
    List.length_append, List.length_cons, List.length_nil,
    List.length_map]
  omega

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- Public query-word bounds imply structured option-frame bounds. -/
theorem AdaptiveOracleReduction.gh_structured_query_bit_bound
    (initial : AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds < initial.roundPolynomial.eval (bitstringEncoding.size input) →
      (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)).size
        (initial.next (input,
          SymPlGH.Reduction.Exact.adaptiveAnswerTrace
            initial.next (value P) input rounds)) ≤
        bound.eval (bitstringEncoding.size input) := by
  obtain ⟨oldBound, hold⟩ := initial.queryLengthBound
  obtain ⟨machine⟩ := publicGHOption_to_framed_polytime
  let outputBound := Polynomial.X + machine.time *
    Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
  refine ⟨outputBound.comp oldBound, ?_⟩
  intro input round hround
  have hpublic := hold input round
    (by simpa only [bitstringEncoding_size] using hround)
  have hmachine := TM2OutputSize.witness_output_length_le
    machine (initial.next
      (input, PlanarCounting.Statement.adaptiveAnswerTrace
        initial.next (value P) input round))
  have henc : ghBits = publicInputBits.toFinEncoding := rfl
  rw [← ghAdaptiveTrace_eq_structured] at ⊢
  rw [← henc] at ⊢
  calc
    _ ≤ outputBound.eval
          ((encodeOption (encodeList encodePlaneGraphInput)
            (initial.next
              (input, PlanarCounting.Statement.adaptiveAnswerTrace
                initial.next (value P)
                input round))).length) := by
          simpa only [outputBound, BitEncoding.size, id_eq,
            Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C,
            Nat.mul_comm] using hmachine
    _ ≤ outputBound.eval (oldBound.eval input.length) :=
      (polynomial_eval_mono outputBound) hpublic
    _ = (outputBound.comp oldBound).eval
        (bitstringEncoding.size input) := by
      simp only [Polynomial.eval_comp, bitstringEncoding_size]

/-- Public answer-history bounds imply fixed-field framed-history bounds. -/
theorem AdaptiveOracleReduction.gh_structured_response_bit_bound
    (initial : AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds ≤ initial.roundPolynomial.eval (bitstringEncoding.size input) →
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)).size
        (SymPlGH.Reduction.Exact.adaptiveAnswerTrace
          initial.next (value P) input rounds) ≤
        bound.eval (bitstringEncoding.size input) := by
  obtain ⟨oldBound, hold⟩ := initial.responseLengthBound
  obtain ⟨machine⟩ :=
    adaptivePublicGHInput_to_framed_polytime P.field
  let pairBound := Polynomial.X + machine.time *
    Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
  let inputBound := Polynomial.X + oldBound + 3
  refine ⟨pairBound.comp inputBound, ?_⟩
  intro input round hround
  let batches := PlanarCounting.Statement.adaptiveAnswerTrace
    initial.next (value P) input round
  have hpublic := hold input round
    (by simpa only [bitstringEncoding_size] using hround)
  have hpairLength :
      (encodeAdaptiveInput (encodeValue P.field)
        (input, batches)).length ≤
      inputBound.eval input.length := by
    have hhistory :
        (encodeList (encodeList (encodeValue P.field)) batches).length ≤
          oldBound.eval input.length := by
      simpa only [batches] using hpublic
    rw [ghAdaptiveInput_length]
    dsimp [inputBound]
    simp only [Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  have hmachine := TM2OutputSize.witness_output_length_le
    machine (input, batches)
  have hfield :
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)).size
          batches ≤
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))).size
            (input, batches) := by
    rw [prodBitEncoding_size]
    simp
  rw [← ghAdaptiveTrace_eq_structured]
  calc
    _ ≤ (prodBitEncoding bitstringEncoding
          (listBitEncoding (listBitEncoding
            (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))).size
              (input, batches) := hfield
    _ ≤ pairBound.eval
          ((encodeAdaptiveInput (encodeValue P.field)
            (input, batches)).length) := by
          change
            ((prodBitEncoding bitstringEncoding
                (listBitEncoding (listBitEncoding
                  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))).encode
              (input, batches)).length ≤
              pairBound.eval
                ((encodeAdaptiveInput (encodeValue P.field)
                  (input, batches)).length)
          simpa only [id_eq,
            pairBound, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_C, Nat.mul_comm] using hmachine
    _ ≤ pairBound.eval (inputBound.eval input.length) :=
      (polynomial_eval_mono pairBound) hpairLength
    _ = (pairBound.comp inputBound).eval
        (bitstringEncoding.size input) := by
      simp only [Polynomial.eval_comp, bitstringEncoding_size]

end SymPlGH.GHStatement
