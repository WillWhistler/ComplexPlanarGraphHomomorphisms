module

public import SymPlGH.Statement.Classification
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Problem.AdaptivePublicCost
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicQuerySerializer
public import SymPlGH.Problem.Binary.BinaryCSPQueryMap
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Bridge.WrappedPairFirst
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveInputProgram
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.PolynomialGrowthAlgebra

/-!
# Finite-query reductions are reductions in the sense of Section 2.3

A costed finite-query reduction between the problems of two presentations
(`PublicFiniteQuery`) asks one batch of plane graphs and recovers the value
from the answers. Read on the words of the statement (a bracketed pair of the
graph code and the list of answer batches), it is an oracle reduction with
one round: a physical pair scanner separates the graph from the answers, the
structured programs compute the batch and the recovery, and fixed writers
print the public query and value words. The transcript bounds follow from the
output-size bounds of the programs and of the values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.Complexity (numberFieldEncoding)

/-- A machine for a function is one for any function with the same words. -/
theorem tm2_congr {α α' β β' Γa Γb : Type} {ea : α → List Γa} {eb : β → List Γb}
    {f : α → β} (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) (r : α' → α)
    {ea' : α' → List Γa} {eb' : β' → List Γb} {f' : α' → β'}
    (hin : ∀ a, ea' a = ea (r a)) (hout : ∀ a, eb' (f' a) = eb (f (r a))) :
    Nonempty (Turing.TM2ComputableInPolyTime ea' eb' f') := by
  obtain ⟨m⟩ := h
  exact ⟨{
    tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    time := m.time
    outputsFun := fun a => by
      rw [hin a, hout a]
      exact m.outputsFun (r a) }⟩

/-- The answers of one presentation, as binary field words. -/
abbrev fieldBits (F : ExactFieldPresentation) : SymPlGH.BitEncoding F.K :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

/-- The structured encoding of a plane graph with a history of answers. -/
abbrev historyPairBits (F : ExactFieldPresentation) :
    SymPlGH.BitEncoding (PlaneGraphInput × List (List F.K)) :=
  prodBitEncoding publicInputBits.toFinEncoding (listBitEncoding (listBitEncoding (fieldBits F)))

/-- **Parsing a reduction input.** A polynomial-time standard TM2 reads the
word of a plane graph paired with a history of answers into the structured
encoding. -/
theorem historyPair_parse_polytime (F : ExactFieldPresentation) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlaneGraphInput (encodeList (encodeList (encodeValue F))))
      (historyPairBits F).encode
      (id : PlaneGraphInput × List (List F.K) → PlaneGraphInput × List (List F.K))) := by
  let V := F.toValueCodecPresentation
  have hval : SymPlGH.Statement.encodeValue V = encodeValue F :=
    funext F.toValueCodecPresentation_encodeValue
  have hboth := WrappedPairUnpacker.bothFields_polytime encodePlaneGraphInput
    (SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeValue V)))
    encodePlaneGraphInput_injective (encodeAdaptiveAnswerTrace_injective V)
    wrapped_encodePlaneGraphInput
    (fun batches => wrapped_encodeList _ batches fun row _ =>
      (wrapped_encodeList _ row fun value _ => bracketWord_encodeValue V value).bracket_word)
  let history := (mapFramedList (mapFramedList (ghPublicAnswerReader F))).comp
    (adaptiveNestedAnswersParser V)
  let parser := history.mapSecond
    (bitizedEncoding encodePlaneGraphInput encodePlaneGraphInput_injective)
  have h := TM2OutputSize.comp_polytime_witnesses hboth parser.polytime
  refine tm2_congr h id (fun p => ?_) (fun p => ?_)
  · simp only [id, encodePair, SymPlGH.Statement.encodePair, ← hval]
    rfl
  · rcases p with ⟨g, batches⟩
    change (historyPairBits F).encode (g, batches) =
      (historyPairBits F).encode (parser.run (g, batches))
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

/-- Polynomial size bounds pull back along a map. -/
theorem polynomiallyBoundedBy_pullback {α β : Type} {f g : β → ℕ}
    (h : PolynomiallyBoundedBy f g) (r : α → β) :
    PolynomiallyBoundedBy (fun a => f (r a)) (fun a => g (r a)) := by
  obtain ⟨c, e, h⟩ := h
  exact ⟨c, e, fun a => h (r a)⟩

theorem publicInputBits_size (input : PlaneGraphInput) :
    SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input = 3 * (encodePlaneGraphInput input).length := by
  change (encodeAlphabetWord (encodePlaneGraphInput input)).length = _
  exact encodeAlphabetWord_length _

variable {q n : ℕ} {P : Presentation q} {Q : Presentation n}

/-- The round of the reduction of a finite query. -/
def queryNext (R : PublicFiniteQuery P Q)
    (p : PlaneGraphInput × List (List Q.field.K)) : Option (List PlaneGraphInput) :=
  some (R.queries p.1)

/-- The recovery of the reduction of a finite query. -/
def queryRecover (R : PublicFiniteQuery P Q)
    (p : PlaneGraphInput × List (List Q.field.K)) : P.field.K :=
  R.recover p.1 (p.2[0]?.getD [])

theorem queryNext_answerTrace_one (R : PublicFiniteQuery P Q) (input : PlaneGraphInput) :
    answerTrace (queryNext R) (value Q) input 1 = [(R.queries input).map (value Q)] := rfl

/-- **A finite-query reduction is a reduction.** -/
def queryOracleReduction (R : PublicFiniteQuery P Q) :
    OracleReduction encodePlaneGraphInput (encodeValue P.field) encodePlaneGraphInput
      (encodeValue Q.field) (value Q) (value P) where
  next := queryNext R
  recover := queryRecover R
  roundPolynomial := 1
  nextPolynomialTime := by
    let I := publicInputBits.toFinEncoding
    let H := listBitEncoding (listBitEncoding (fieldBits Q.field))
    have h1 := TM2OutputSize.comp_polytime_witnesses (historyPair_parse_polytime Q.field)
      (projectFirst I H).polytime
    have h2 := TM2OutputSize.comp_polytime_witnesses h1 R.queryProgram.polytime
    have h3 := TM2OutputSize.comp_polytime_witnesses h2
      (optionSome (listBitEncoding I)).polytime
    have h4 := TM2OutputSize.comp_polytime_witnesses h3 structuredGHOption_to_public_polytime
    refine tm2_congr h4 id (fun _ => rfl) (fun p => ?_)
    change _ = encodeOption (encodeList encodePlaneGraphInput)
      (some (R.queryProgram.run p.1))
    rw [R.queryProgram_run]
    rfl
  recoveryPolynomialTime := by
    let I := publicInputBits.toFinEncoding
    let A := listBitEncoding (fieldBits Q.field)
    let H := listBitEncoding A
    let pair := prodBitEncoding I H
    let first := (selectFramedListGetD A ([] : List Q.field.K)).comp
      ((constant pair natBitEncoding 0).fanout (projectSecond I H))
    let G := R.recoveryProgram.comp ((projectFirst I H).fanout first)
    have h1 := TM2OutputSize.comp_polytime_witnesses (historyPair_parse_polytime Q.field)
      G.polytime
    have h2 := TM2OutputSize.comp_polytime_witnesses h1 P.field.planar_hom_answer_writer
    refine tm2_congr h2 id (fun _ => rfl) (fun p => ?_)
    change _ = encodeValue P.field (G.run p)
    simp only [G, first, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, selectFramedListGetD_run, R.recoveryProgram_run]
    rfl
  queryLengthBound := by
    have hq : PolynomiallyBoundedBy
        (fun x => (listBitEncoding publicInputBits.toFinEncoding).size (R.queries x))
        (fun x => (encodePlaneGraphInput x).length) := by
      have h := R.queryProgram.outputSize
      rw [show R.queryProgram.run = R.queries from funext R.queryProgram_run] at h
      exact h.trans ⟨3, 1, fun x => by dsimp only; rw [publicInputBits_size]; simp⟩
    obtain ⟨b, hb⟩ := (hq.add (PolynomiallyBoundedBy.const 1)).exists_polynomial_majorant
    refine ⟨b, fun input round _ => ?_⟩
    calc _ ≤ (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)).size
          (some (R.queries input)) := ghNextWord_length_le_framedSize _
      _ = _ := optionBitEncoding_size_some _ _
      _ ≤ _ := hb input
  responseLengthBound := by
    have hq : PolynomiallyBoundedBy
        (fun x => (listBitEncoding publicInputBits.toFinEncoding).size (R.queries x))
        (fun x => (encodePlaneGraphInput x).length) := by
      have h := R.queryProgram.outputSize
      rw [show R.queryProgram.run = R.queries from funext R.queryProgram_run] at h
      exact h.trans ⟨3, 1, fun x => by dsimp only; rw [publicInputBits_size]; simp⟩
    have hans : PolynomiallyBoundedBy
        (fun x => (listBitEncoding (fieldBits Q.field)).size ((R.queries x).map (value Q)))
        (fun x => (encodePlaneGraphInput x).length) :=
      (polynomiallyBoundedBy_pullback (ghFieldValue_polynomialOutputSize Q).listMap R.queries).trans hq
    have hhist : PolynomiallyBoundedBy
        (fun x => (listBitEncoding (listBitEncoding (fieldBits Q.field))).size
          [(R.queries x).map (value Q)])
        (fun x => (encodePlaneGraphInput x).length) := by
      refine ((hans.add hans).add (PolynomiallyBoundedBy.const
        ((listBitEncoding (listBitEncoding (fieldBits Q.field))).size [] + 2))).mono_output
          fun x => ?_
      have := nestedListBitEncoding_size_append_one (fieldBits Q.field) []
        ((R.queries x).map (value Q))
      simp only [List.nil_append] at this
      omega
    have hpub : PolynomiallyBoundedBy
        (fun x => (encodeList (encodeList (encodeValue Q.field)) [(R.queries x).map (value Q)]).length)
        (fun x => (encodePlaneGraphInput x).length) := by
      have hw := (ghFieldHistoryToPublic Q.field).outputSize
      rw [show (ghFieldHistoryToPublic Q.field).run = id from
        funext (ghFieldHistoryToPublic_run Q.field)] at hw
      refine ((polynomiallyBoundedBy_pullback hw fun x => [(R.queries x).map (value Q)]).trans hhist).mono_output
        fun x => ghAnswerWord_length_le_framedSize Q.field _
    obtain ⟨b, hb⟩ := (hpub.add (PolynomiallyBoundedBy.const 2)).exists_polynomial_majorant
    refine ⟨b, fun input round hround => ?_⟩
    have hround' : round ≤ 1 := by simpa using hround
    interval_cases round
    · have := hb input
      simp only [answerTrace, encodeList, List.flatMap_nil] at this ⊢
      simp only [List.length_append, List.length_singleton, List.length_nil] at this ⊢
      omega
    · rw [queryNext_answerTrace_one R]
      have := hb input
      omega
  correct := by
    intro input
    rw [Polynomial.eval_one, queryNext_answerTrace_one R]
    exact R.correct input

/-- **A finite-query reduction gives a reduction.** -/
theorem reduces_of_publicFiniteQuery (R : PublicFiniteQuery P Q) : Reduces P Q :=
  ⟨queryOracleReduction R⟩

theorem reduces_of_nonempty (h : Nonempty (PublicFiniteQuery P Q)) : Reduces P Q :=
  h.elim fun R => reduces_of_publicFiniteQuery R

end SymPlGH.Classification
