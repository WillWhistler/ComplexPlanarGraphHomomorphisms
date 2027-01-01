module

public import SymPlGH.Problem.AdaptivePublicReduction

/-!
# Structured adaptive reductions as public adaptive reductions, for any query words

A structured adaptive reduction to an oracle with answers in a fixed number
field, whose queries are written as the bitized form of a public word
`encode : Query → List Alphabet`, is an adaptive oracle reduction in the sense
of the public statement, with queries written by `encode` and answers in the
public rational-coordinate value word. The planar graph-homomorphism case is
`SymPlGH.GHStatement.isTuringHard_of_structuredGHAdaptive`; the proof here is
the same with the query word left free.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity
open SymPlGH.GHStatement (adaptivePublicGHInput_to_framed_polytime ghFieldHistoryToPublic
  ghFieldHistoryToPublic_run ghAnswerWord_length_le_framedSize ghAdaptiveTrace_eq_structured)

variable {Query : Type} (encode : Query → List Alphabet) (hinj : Function.Injective encode)

/-- The physical serializer of a framed list of queries into the public list
word. -/
def queryListSerializer :
    Program (List Query) (List Alphabet)
      (listBitEncoding (bitizedEncoding encode hinj))
      alphabetWordBitEncoding := by
  let hscan := ListDeserializer.framedToBitizedAnyWitness
    (bitizedEncoding encode hinj) encode (fun _ => rfl)
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      (listBitEncoding (bitizedEncoding encode hinj)).encode
      alphabetWordBitEncoding.encode
      (encodeList encode)) :=
    ⟨{
      tm := hscan.tm
      inputAlphabet := hscan.inputAlphabet
      outputAlphabet := hscan.outputAlphabet
      time := hscan.time
      outputsFun := by
        intro queries
        exact hscan.outputsFun queries
    }⟩
  exact Program.ofPolytime _ _ _ hmachine

theorem queryListSerializer_run (queries : List Query) :
    (queryListSerializer encode hinj).run queries = encodeList encode queries := rfl

/-- The structured optional query batch converts to the public option word. -/
theorem structuredOption_to_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (optionBitEncoding (listBitEncoding (bitizedEncoding encode hinj))).encode
      (encodeOption (encodeList encode))
      (id : Option (List Query) → Option (List Query))) := by
  let serializer := mapOptionProgram (queryListSerializer encode hinj) ([] : List Query)
  have htag := TM2OutputSize.comp_polytime_witnesses
    serializer.polytime
    ⟨AdaptiveOptionTagMachine.bitizePublicOptionWitness⟩
  have hpublic := TM2OutputSize.comp_polytime_witnesses htag
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness
      (encodeOption id : Option (List Alphabet) → List Alphabet)⟩
  have hrun : serializer.run =
      fun decision => decision.map (encodeList encode) := by
    funext decision
    rw [mapOptionProgram_run]
    exact congrArg (fun f => decision.map f)
      (funext (queryListSerializer_run encode hinj))
  obtain ⟨machine⟩ := hpublic
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro decision
  cases decision with
  | none => simpa [hrun, Function.comp_def, encodeOption] using
      machine.outputsFun none
  | some queries =>
      simpa [hrun, Function.comp_def, encodeOption] using
        machine.outputsFun (some queries)

theorem nextWord_length_le_framedSize (decision : Option (List Query)) :
    (encodeOption (encodeList encode) decision).length ≤
      (optionBitEncoding (listBitEncoding (bitizedEncoding encode hinj))).size decision := by
  cases decision with
  | none => rfl
  | some queries =>
      have h := encodeList_length_le_bitizedList_size encode hinj queries
      have hquery : (encodeList encode queries).length ≤
          (listBitEncoding (bitizedEncoding encode hinj)).size queries := by
        simpa [SymPlGH.Statement.encodeList, PlanarCounting.Statement.encodeList] using h
      simpa only [encodeOption, List.length_cons,
        optionBitEncoding_size_some] using Nat.add_le_add_right hquery 1

variable (F : ExactFieldPresentation) {source : List Bool → ℕ} {oracle : Query → F.K}

/-- The structured reduction type for queries written by `encode` and answers
in the fixed number-field word. -/
abbrev StructuredAdaptive (source : List Bool → ℕ) (oracle : Query → F.K) : Type :=
  StructuredAdaptiveFiniteQuery bitstringEncoding (bitizedEncoding encode hinj) natBitEncoding
    (numberFieldEncoding F.planarHomBasis).toFinEncoding source oracle

theorem StructuredAdaptive.next_polytime (reduction : StructuredAdaptive encode hinj F
      source oracle) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F))
      (encodeOption (encodeList encode))
      reduction.next) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime F
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput reduction.nextProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore (structuredOption_to_public_polytime encode hinj)
  have hrun : reduction.nextProgram.run = reduction.next :=
    funext reduction.nextProgram_run
  simpa [Function.comp_def, id, hrun] using hpublic

theorem StructuredAdaptive.recovery_polytime
    (reduction : StructuredAdaptive encode hinj F source oracle) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F))
      encodeNat reduction.recover) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime F
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput reduction.recoveryProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore ⟨naturalToStatementPolytimeWitness⟩
  have hrun : reduction.recoveryProgram.run = reduction.recover :=
    funext reduction.recoveryProgram_run
  have hnat : SymPlGH.Statement.encodeNat =
      PlanarCounting.Statement.encodeNat := rfl
  rw [hnat] at hpublic
  simpa [Function.comp_def, id, hrun] using hpublic

theorem StructuredAdaptive.queryLengthBound
    (reduction : StructuredAdaptive encode hinj F source oracle) :
    ∃ bound : Polynomial ℕ,
      ∀ (input : List Bool) (round : ℕ),
        round < reduction.roundPolynomial.eval input.length →
        (encodeOption (encodeList encode)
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
    _ ≤ (optionBitEncoding (listBitEncoding (bitizedEncoding encode hinj))).size
          (reduction.next (input,
            PlanarCounting.Statement.adaptiveAnswerTrace reduction.next
              oracle input round)) := nextWord_length_le_framedSize encode hinj _
    _ ≤ bound.eval (bitstringEncoding.size input) := by
      rw [ghAdaptiveTrace_eq_structured]
      exact hbound input round hround'
    _ = bound.eval input.length := by simp

theorem StructuredAdaptive.responseLengthBound
    (reduction : StructuredAdaptive encode hinj F source oracle) :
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

theorem StructuredAdaptive.publicCorrect
    (reduction : StructuredAdaptive encode hinj F source oracle) (input : List Bool) :
    reduction.recover (input,
      PlanarCounting.Statement.adaptiveAnswerTrace reduction.next
        oracle input
        (reduction.roundPolynomial.eval input.length)) =
      source input := by
  have h := reduction.correct input
  rw [reduction.rounds_eq, bitstringEncoding_size] at h
  simpa only [ghAdaptiveTrace_eq_structured] using h

/-- A structured adaptive reduction is a public adaptive oracle reduction to
the same oracle, with queries written by `encode` and answers in the public
value word. -/
def StructuredAdaptive.toAdaptiveOracleReduction
    (reduction : StructuredAdaptive encode hinj F source oracle) :
    AdaptiveOracleReduction encode (encodeValue F) oracle source where
  next := reduction.next
  recover := reduction.recover
  roundPolynomial := reduction.roundPolynomial
  nextPolynomialTime := StructuredAdaptive.next_polytime encode hinj F reduction
  recoveryPolynomialTime := StructuredAdaptive.recovery_polytime encode hinj F reduction
  queryLengthBound := StructuredAdaptive.queryLengthBound encode hinj F reduction
  responseLengthBound := StructuredAdaptive.responseLengthBound encode hinj F reduction
  correct := StructuredAdaptive.publicCorrect encode hinj F reduction

/-- Structured adaptive reductions from every counting problem give public
Turing hardness of the oracle, with queries written by `encode`. -/
theorem isTuringHard_of_structuredAdaptive
    (reductions : ∀ problem : CountingProblem,
      Nonempty (StructuredAdaptive encode hinj F problem.count oracle)) :
    PlanarCounting.Statement.IsTuringHard encode (encodeValue F) oracle := by
  intro problem
  obtain ⟨reduction⟩ := reductions problem
  exact Or.inr ⟨StructuredAdaptive.toAdaptiveOracleReduction encode hinj F reduction⟩

end SymPlGH.Paper
