module

public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveSize
public import SymPlGH.Complexity.PolynomialBound

/-!
# Public transcript bounds for adaptive GH reductions

The challenge and structured adaptive traces make the same oracle calls.
The public query word fits inside its Boolean frame. The nested public
answer word is bounded by the fixed-field framed history through a physical
polynomial-time answer writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

/-- The adaptive trace agrees with the structured trace. -/
theorem ghAdaptiveTrace_eq_structured
    {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : List Bool) (rounds : ℕ) :
    PlanarCounting.Statement.adaptiveAnswerTrace next oracle input rounds =
      SymPlGH.Reduction.Exact.adaptiveAnswerTrace next oracle input
        rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      simp only [PlanarCounting.Statement.adaptiveAnswerTrace,
        SymPlGH.Reduction.Exact.adaptiveAnswerTrace, ih]
      rfl

/-- The next query word is bounded by the framed size. -/
theorem ghNextWord_length_le_framedSize
    (decision : Option (List PlaneGraphInput)) :
    (encodeOption (encodeList encodePlaneGraphInput) decision).length ≤
      (optionBitEncoding
        (listBitEncoding publicInputBits.toFinEncoding)).size decision := by
  cases decision with
  | none => rfl
  | some queries =>
      have h := encodeList_length_le_bitizedList_size
        encodePlaneGraphInput encodePlaneGraphInput_injective queries
      have hquery : (encodeList encodePlaneGraphInput queries).length ≤
          (listBitEncoding publicInputBits.toFinEncoding).size queries := by
        simpa [publicInputBits, BitEncoding.toFinEncoding,
          BitEncoding.ofLocal, SymPlGH.Statement.encodeList,
          PlanarCounting.Statement.encodeList] using h
      simpa only [encodeOption, List.length_cons,
        optionBitEncoding_size_some] using Nat.add_le_add_right hquery 1

/-- The answer word of a batch transcript has length at most the framed encoded size of the
    batches. -/
theorem ghAnswerWord_length_le_framedSize
    (F : ExactFieldPresentation) (batches : List (List F.K)) :
    (encodeList (encodeList (encodeValue F)) batches).length ≤
      (listBitEncoding (listBitEncoding
        (valueBitEncoding F.toValueCodecPresentation))).size batches := by
  have h := SymPlGH.Bridge.adaptiveAnswerWord_length_le_framedSize
    F.toValueCodecPresentation batches
  have hval : SymPlGH.Statement.encodeValue
      F.toValueCodecPresentation = encodeValue F := by
    funext value
    exact F.toValueCodecPresentation_encodeValue value
  have hlist : SymPlGH.Statement.encodeList
      (SymPlGH.Statement.encodeList
        (SymPlGH.Statement.encodeValue
          F.toValueCodecPresentation)) =
      PlanarCounting.Statement.encodeList
        (PlanarCounting.Statement.encodeList (encodeValue F)) := by
    rw [hval]
    rfl
  rw [hlist] at h
  exact h

variable (F : ExactFieldPresentation)
variable {source : List Bool → ℕ}
variable {oracle : PlaneGraphInput → F.K}

/-- The structured query-bit bound bounds the exact public next-round word. -/
theorem StructuredAdaptiveFiniteQuery.public_gh_query_length_bound
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits.toFinEncoding
      natBitEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      source oracle) :
    ∃ bound : Polynomial ℕ,
      ∀ (input : List Bool) (round : ℕ),
        round < reduction.roundPolynomial.eval input.length →
        (encodeOption (encodeList encodePlaneGraphInput)
          (reduction.next (input,
            PlanarCounting.Statement.adaptiveAnswerTrace reduction.next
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
        (listBitEncoding publicInputBits.toFinEncoding)).size
          (reduction.next (input,
            PlanarCounting.Statement.adaptiveAnswerTrace reduction.next
              oracle input round)) := ghNextWord_length_le_framedSize _
    _ ≤ bound.eval (bitstringEncoding.size input) := by
      rw [ghAdaptiveTrace_eq_structured]
      exact hbound input round hround'
    _ = bound.eval input.length := by simp

/-- The fixed-field transcript bound also pays for the public rational-
coordinate answer history. -/
theorem StructuredAdaptiveFiniteQuery.public_gh_response_length_bound
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits.toFinEncoding
      natBitEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      source oracle) :
    ∃ bound : Polynomial ℕ,
      ∀ (input : List Bool) (round : ℕ),
        round ≤ reduction.roundPolynomial.eval input.length →
        (encodeList (encodeList (encodeValue F))
          (PlanarCounting.Statement.adaptiveAnswerTrace reduction.next
            oracle input round)).length ≤
          bound.eval input.length := by
  obtain ⟨answerBound, hanswerBound⟩ :=
    (ghFieldHistoryToPublic F).outputSize.exists_polynomial_majorant
  obtain ⟨responseBound, hresponseBound⟩ :=
    reduction.responseBitBound
  refine ⟨answerBound.comp responseBound, ?_⟩
  intro input round hround
  let batches := PlanarCounting.Statement.adaptiveAnswerTrace
    reduction.next oracle input round
  have hround' : round ≤
      reduction.roundPolynomial.eval (bitstringEncoding.size input) := by
    simpa only [bitstringEncoding_size] using hround
  have hresponse :
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding)).size
          batches ≤ responseBound.eval input.length := by
    dsimp [batches]
    rw [ghAdaptiveTrace_eq_structured]
    simpa only [bitstringEncoding_size] using
      hresponseBound input round hround'
  calc
    _ ≤ (listBitEncoding (listBitEncoding
        (valueBitEncoding F.toValueCodecPresentation))).size batches :=
      ghAnswerWord_length_le_framedSize F batches
    _ = (listBitEncoding (listBitEncoding
        (valueBitEncoding F.toValueCodecPresentation))).size
          ((ghFieldHistoryToPublic F).run batches) := by simp
    _ ≤ answerBound.eval
          ((listBitEncoding (listBitEncoding
            (numberFieldEncoding F.planarHomBasis).toFinEncoding)).size
              batches) := hanswerBound batches
    _ ≤ answerBound.eval (responseBound.eval input.length) :=
      (polynomial_eval_mono answerBound) hresponse
    _ = (answerBound.comp responseBound).eval input.length := by simp

/-- Correctness uses the same query order and exact field answers in both
adaptive-trace definitions. -/
theorem StructuredAdaptiveFiniteQuery.public_gh_correct
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits.toFinEncoding
      natBitEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      source oracle)
    (input : List Bool) :
    reduction.recover (input,
      PlanarCounting.Statement.adaptiveAnswerTrace reduction.next
        oracle input
        (reduction.roundPolynomial.eval input.length)) =
      source input := by
  have h := reduction.correct input
  rw [reduction.rounds_eq, bitstringEncoding_size] at h
  simpa only [ghAdaptiveTrace_eq_structured] using h

end SymPlGH.GHStatement
