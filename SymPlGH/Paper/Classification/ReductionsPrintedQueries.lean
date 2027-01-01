module

public import SymPlGH.Paper.Classification.B3Reduces
public import SymPlGH.Paper.TwoSortedHardPublic

/-!
# Finite-query reductions are oracle reductions, for any words of inputs and questions

Section 2.3 compares problems by polynomial-time reductions whose inputs and
questions are planar graphs, with their two sides named for a bipartite
problem. A costed finite-query reduction asks one batch of questions and
recovers the value from the answers. When the inputs are written by a word
map with one outer bracket pair and the questions by any injective word map,
it is an oracle reduction with one round, in the words of these maps; for the
planar graph-homomorphism problems on both sides this is
`queryOracleReduction`. The answers are values in fixed number fields.

* `wordQueryOracleReduction`: the reduction.
* `wordQueryOracleReduction_next`, `wordQueryOracleReduction_roundPolynomial`:
  it asks the batch of the finite-query reduction, in one round.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.Complexity (numberFieldEncoding)

variable {Input Query : Type} (encodeInput : Input → List Alphabet)
  (injInput : Function.Injective encodeInput)
  (wrappedInput : ∀ input, WrappedBracketWord (encodeInput input))
  (encodeQuery : Query → List Alphabet) (injQuery : Function.Injective encodeQuery)

/-- The structured encoding of an input with a history of answers. -/
abbrev wordHistoryBits (F : ExactFieldPresentation) :
    SymPlGH.BitEncoding (Input × List (List F.K)) :=
  prodBitEncoding (bitizedEncoding encodeInput injInput)
    (listBitEncoding (listBitEncoding (fieldBits F)))

include wrappedInput in
/-- **Parsing a reduction input.** A polynomial-time standard TM2 reads the
word of an input paired with a history of answers into the structured
encoding. -/
theorem wordHistory_parse_polytime (F : ExactFieldPresentation) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeInput (encodeList (encodeList (encodeValue F))))
      (wordHistoryBits encodeInput injInput F).encode
      (id : Input × List (List F.K) → Input × List (List F.K))) := by
  let V := F.toValueCodecPresentation
  have hval : SymPlGH.Statement.encodeValue V = encodeValue F :=
    funext F.toValueCodecPresentation_encodeValue
  have hboth := WrappedPairUnpacker.bothFields_polytime encodeInput
    (SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeValue V)))
    injInput (encodeAdaptiveAnswerTrace_injective V) wrappedInput
    (fun batches => wrapped_encodeList _ batches fun row _ =>
      (wrapped_encodeList _ row fun value _ => bracketWord_encodeValue V value).bracket_word)
  let history := (mapFramedList (mapFramedList (ghPublicAnswerReader F))).comp
    (adaptiveNestedAnswersParser V)
  let parser := history.mapSecond (bitizedEncoding encodeInput injInput)
  have h := TM2OutputSize.comp_polytime_witnesses hboth parser.polytime
  refine tm2_congr h id (fun p => ?_) (fun p => ?_)
  · simp only [id, encodePair, SymPlGH.Statement.encodePair, ← hval]
    rfl
  · rcases p with ⟨g, batches⟩
    change (wordHistoryBits encodeInput injInput F).encode (g, batches) =
      (wordHistoryBits encodeInput injInput F).encode (parser.run (g, batches))
    congr 1
    simp only [parser, Program.mapSecond_run]
    show (g, batches) = (g, (mapFramedList (mapFramedList (ghPublicAnswerReader F))).run
      ((adaptiveNestedAnswersParser V).run batches))
    rw [adaptiveNestedAnswersParser_run]
    have hid : ∀ xs : List (List F.K),
        (mapFramedList (mapFramedList (ghPublicAnswerReader F))).run xs = xs := fun xs => by
      show xs.map (fun row => row.map id) = xs
      simp
    exact (congrArg (Prod.mk g) (hid batches)).symm

theorem bitizedEncoding_size (input : Input) :
    SymPlGH.BitEncoding.size (bitizedEncoding encodeInput injInput) input =
      3 * (encodeInput input).length := by
  change (encodeAlphabetWord (encodeInput input)).length = _
  exact encodeAlphabetWord_length _

variable {F G : ExactFieldPresentation} {source : Input → F.K} {oracle : Query → G.K}

/-- The round of the reduction of a finite query. -/
def wordQueryNext
    (R : StructuredFiniteQuery (bitizedEncoding encodeInput injInput)
      (bitizedEncoding encodeQuery injQuery) (fieldBits F) (fieldBits G) source oracle)
    (p : Input × List (List G.K)) : Option (List Query) :=
  some (R.queries p.1)

/-- The recovery of the reduction of a finite query. -/
def wordQueryRecover
    (R : StructuredFiniteQuery (bitizedEncoding encodeInput injInput)
      (bitizedEncoding encodeQuery injQuery) (fieldBits F) (fieldBits G) source oracle)
    (p : Input × List (List G.K)) : F.K :=
  R.recover p.1 (p.2[0]?.getD [])

theorem wordQueryNext_answerTrace_one
    (R : StructuredFiniteQuery (bitizedEncoding encodeInput injInput)
      (bitizedEncoding encodeQuery injQuery) (fieldBits F) (fieldBits G) source oracle)
    (input : Input) :
    answerTrace (wordQueryNext encodeInput injInput encodeQuery injQuery R) oracle input 1 =
      [(R.queries input).map oracle] := rfl

/-- **A finite-query reduction is an oracle reduction**, for inputs written by
`encodeInput` and questions written by `encodeQuery`, given a polynomial bound
on the size of the answers of the oracle. -/
def wordQueryOracleReduction
    (R : StructuredFiniteQuery (bitizedEncoding encodeInput injInput)
      (bitizedEncoding encodeQuery injQuery) (fieldBits F) (fieldBits G) source oracle)
    (answerSize : PolynomialOutputSize (bitizedEncoding encodeQuery injQuery) (fieldBits G) oracle) :
    OracleReduction encodeInput (encodeValue F) encodeQuery (encodeValue G) oracle source where
  next := wordQueryNext encodeInput injInput encodeQuery injQuery R
  recover := wordQueryRecover encodeInput injInput encodeQuery injQuery R
  roundPolynomial := 1
  nextPolynomialTime := by
    let I := bitizedEncoding encodeInput injInput
    let H := listBitEncoding (listBitEncoding (fieldBits G))
    have h1 := TM2OutputSize.comp_polytime_witnesses
      (wordHistory_parse_polytime encodeInput injInput wrappedInput G)
      (projectFirst I H).polytime
    have h2 := TM2OutputSize.comp_polytime_witnesses h1 R.queryProgram.polytime
    have h3 := TM2OutputSize.comp_polytime_witnesses h2
      (optionSome (listBitEncoding (bitizedEncoding encodeQuery injQuery))).polytime
    have h4 := TM2OutputSize.comp_polytime_witnesses h3
      (SymPlGH.Paper.structuredOption_to_public_polytime encodeQuery injQuery)
    refine tm2_congr h4 id (fun _ => rfl) (fun p => ?_)
    change _ = encodeOption (encodeList encodeQuery) (some (R.queryProgram.run p.1))
    rw [R.queryProgram_run]
    rfl
  recoveryPolynomialTime := by
    let I := bitizedEncoding encodeInput injInput
    let A := listBitEncoding (fieldBits G)
    let H := listBitEncoding A
    let pair := prodBitEncoding I H
    let first := (selectFramedListGetD A ([] : List G.K)).comp
      ((constant pair natBitEncoding 0).fanout (projectSecond I H))
    let Gm := R.recoveryProgram.comp ((projectFirst I H).fanout first)
    have h1 := TM2OutputSize.comp_polytime_witnesses
      (wordHistory_parse_polytime encodeInput injInput wrappedInput G) Gm.polytime
    have h2 := TM2OutputSize.comp_polytime_witnesses h1 F.planar_hom_answer_writer
    refine tm2_congr h2 id (fun _ => rfl) (fun p => ?_)
    change _ = encodeValue F (Gm.run p)
    simp only [Gm, first, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, selectFramedListGetD_run, R.recoveryProgram_run]
    rfl
  queryLengthBound := by
    have hq : PolynomiallyBoundedBy
        (fun x => (listBitEncoding (bitizedEncoding encodeQuery injQuery)).size (R.queries x))
        (fun x => (encodeInput x).length) := by
      have h := R.queryProgram.outputSize
      rw [show R.queryProgram.run = R.queries from funext R.queryProgram_run] at h
      exact h.trans ⟨3, 1, fun x => by
        have h3 := bitizedEncoding_size encodeInput injInput x
        simp only [pow_one]
        omega⟩
    obtain ⟨b, hb⟩ := (hq.add (PolynomiallyBoundedBy.const 1)).exists_polynomial_majorant
    refine ⟨b, fun input round _ => ?_⟩
    calc _ ≤ (optionBitEncoding (listBitEncoding (bitizedEncoding encodeQuery injQuery))).size
          (some (R.queries input)) :=
          SymPlGH.Paper.nextWord_length_le_framedSize encodeQuery injQuery _
      _ = _ := optionBitEncoding_size_some _ _
      _ ≤ _ := hb input
  responseLengthBound := by
    have hq : PolynomiallyBoundedBy
        (fun x => (listBitEncoding (bitizedEncoding encodeQuery injQuery)).size (R.queries x))
        (fun x => (encodeInput x).length) := by
      have h := R.queryProgram.outputSize
      rw [show R.queryProgram.run = R.queries from funext R.queryProgram_run] at h
      exact h.trans ⟨3, 1, fun x => by
        have h3 := bitizedEncoding_size encodeInput injInput x
        simp only [pow_one]
        omega⟩
    have hans : PolynomiallyBoundedBy
        (fun x => (listBitEncoding (fieldBits G)).size ((R.queries x).map oracle))
        (fun x => (encodeInput x).length) :=
      (polynomiallyBoundedBy_pullback answerSize.listMap R.queries).trans hq
    have hhist : PolynomiallyBoundedBy
        (fun x => (listBitEncoding (listBitEncoding (fieldBits G))).size
          [(R.queries x).map oracle])
        (fun x => (encodeInput x).length) := by
      refine ((hans.add hans).add (PolynomiallyBoundedBy.const
        ((listBitEncoding (listBitEncoding (fieldBits G))).size [] + 2))).mono_output
          fun x => ?_
      have := nestedListBitEncoding_size_append_one (fieldBits G) []
        ((R.queries x).map oracle)
      simp only [List.nil_append] at this
      omega
    have hpub : PolynomiallyBoundedBy
        (fun x => (encodeList (encodeList (encodeValue G)) [(R.queries x).map oracle]).length)
        (fun x => (encodeInput x).length) := by
      have hw := (ghFieldHistoryToPublic G).outputSize
      rw [show (ghFieldHistoryToPublic G).run = id from
        funext (ghFieldHistoryToPublic_run G)] at hw
      refine ((polynomiallyBoundedBy_pullback hw fun x => [(R.queries x).map oracle]).trans
        hhist).mono_output fun x => ghAnswerWord_length_le_framedSize G _
    obtain ⟨b, hb⟩ := (hpub.add (PolynomiallyBoundedBy.const 2)).exists_polynomial_majorant
    refine ⟨b, fun input round hround => ?_⟩
    have hround' : round ≤ 1 := by simpa using hround
    interval_cases round
    · have := hb input
      simp only [answerTrace, encodeList, List.flatMap_nil] at this ⊢
      simp only [List.length_append, List.length_singleton, List.length_nil] at this ⊢
      omega
    · rw [wordQueryNext_answerTrace_one encodeInput injInput encodeQuery injQuery R]
      have := hb input
      omega
  correct := by
    intro input
    rw [Polynomial.eval_one, wordQueryNext_answerTrace_one encodeInput injInput encodeQuery
      injQuery R]
    exact R.correct input

theorem wordQueryOracleReduction_roundPolynomial
    (R : StructuredFiniteQuery (bitizedEncoding encodeInput injInput)
      (bitizedEncoding encodeQuery injQuery) (fieldBits F) (fieldBits G) source oracle)
    (answerSize : PolynomialOutputSize (bitizedEncoding encodeQuery injQuery) (fieldBits G) oracle) :
    (wordQueryOracleReduction encodeInput injInput wrappedInput encodeQuery injQuery R
      answerSize).roundPolynomial = 1 := rfl

theorem wordQueryOracleReduction_next
    (R : StructuredFiniteQuery (bitizedEncoding encodeInput injInput)
      (bitizedEncoding encodeQuery injQuery) (fieldBits F) (fieldBits G) source oracle)
    (answerSize : PolynomialOutputSize (bitizedEncoding encodeQuery injQuery) (fieldBits G) oracle)
    (input : Input) (answers : List (List G.K)) :
    (wordQueryOracleReduction encodeInput injInput wrappedInput encodeQuery injQuery R
      answerSize).next (input, answers) = some (R.queries input) := rfl

end SymPlGH.Classification
