module

public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveSize
public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Reduction.AdaptiveFiniteQuery

/-!
# Semantic and size fields of the adaptive challenge bridge

The structured and public adaptive traces have the same ordered oracle
calls. Their source-size measures agree exactly. The public option and
answer-history words fit within the structured Boolean frames, so the
same round, query and response polynomials transfer unchanged. The
standard-TM2 representation adapters remain separate from these facts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- The two independently defined adaptive traces agree at every
finite round, including after a `none` decision. -/
theorem adaptiveAnswerTrace_statement_eq_structured
    {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : List Bool) (rounds : ℕ) :
    SymPlGH.Statement.adaptiveAnswerTrace next oracle input rounds =
      SymPlGH.Reduction.Exact.adaptiveAnswerTrace next oracle input
        rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      simp only [SymPlGH.Statement.adaptiveAnswerTrace,
        SymPlGH.Reduction.Exact.adaptiveAnswerTrace, ih]
      rfl

variable {d : ℕ} (P : Presentation d)
variable {source : List Bool → ℕ}
variable {oracle : PlaneInput P → P.K}

/-- The structured next-batch bound is already a bound in the public
option encoding, with no polynomial inflation. -/
theorem StructuredAdaptiveFiniteQuery.publicQueryLengthBound
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source oracle) :
    ∃ bound : Polynomial ℕ,
      ∀ (input : List Bool) (round : ℕ),
        round < reduction.roundPolynomial.eval input.length →
        (encodeOption (encodeList (encodePlaneInput P))
          (reduction.next (input,
            SymPlGH.Statement.adaptiveAnswerTrace reduction.next
              oracle input round))).length ≤
          bound.eval input.length := by
  obtain ⟨bound, hbound⟩ := reduction.queryBitBound
  refine ⟨bound, ?_⟩
  intro input round hround
  have hround' : round <
      reduction.roundPolynomial.eval (bitstringEncoding.size input) := by
    simpa only [bitstringEncoding_size] using hround
  calc
    _ ≤ (optionBitEncoding
        (listBitEncoding (planeInputBitEncoding P))).size
          (reduction.next (input,
            SymPlGH.Statement.adaptiveAnswerTrace reduction.next
              oracle input round)) :=
        adaptiveNextWord_length_le_framedSize P _
    _ ≤ bound.eval (bitstringEncoding.size input) := by
      rw [adaptiveAnswerTrace_statement_eq_structured]
      exact hbound input round hround'
    _ = bound.eval input.length := by simp

/-- The structured full answer-history bound is a public transcript
bound with the same polynomial. -/
theorem StructuredAdaptiveFiniteQuery.public_response_length_bound
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source oracle) :
    ∃ bound : Polynomial ℕ,
      ∀ (input : List Bool) (round : ℕ),
        round ≤ reduction.roundPolynomial.eval input.length →
        (encodeList (encodeList (encodeValue P))
          (SymPlGH.Statement.adaptiveAnswerTrace reduction.next
            oracle input round)).length ≤
          bound.eval input.length := by
  obtain ⟨bound, hbound⟩ := reduction.responseBitBound
  refine ⟨bound, ?_⟩
  intro input round hround
  have hround' : round ≤
      reduction.roundPolynomial.eval (bitstringEncoding.size input) := by
    simpa only [bitstringEncoding_size] using hround
  calc
    _ ≤ (listBitEncoding
        (listBitEncoding (valueBitEncoding P))).size
          (SymPlGH.Statement.adaptiveAnswerTrace reduction.next
            oracle input round) :=
        adaptiveAnswerWord_length_le_framedSize P _
    _ ≤ bound.eval (bitstringEncoding.size input) := by
      rw [adaptiveAnswerTrace_statement_eq_structured]
      exact hbound input round hround'
    _ = bound.eval input.length := by simp

/-- The structured correctness equation uses exactly the same oracle
answers and number of rounds as the public adaptive reduction. -/
theorem StructuredAdaptiveFiniteQuery.publicCorrect
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source oracle)
    (input : List Bool) :
    reduction.recover (input,
      SymPlGH.Statement.adaptiveAnswerTrace reduction.next
        oracle input
        (reduction.roundPolynomial.eval input.length)) =
      source input := by
  have h := reduction.correct input
  rw [reduction.rounds_eq, bitstringEncoding_size] at h
  simpa only [adaptiveAnswerTrace_statement_eq_structured] using h

end SymPlGH.Bridge
