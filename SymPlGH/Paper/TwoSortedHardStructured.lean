module

public import SymPlGH.Paper.TwoSortedHardPublic
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding

/-!
# Public reductions as structured adaptive reductions, for any query words

The converse of `isTuringHard_of_structuredAdaptive`. Let the public query
word `encode` be injective, injective on bracketed lists, and wrapped in one
balanced outer bracket pair. Then a public truth-table reduction is a public
adaptive reduction with one round, and a public adaptive reduction is a
structured adaptive reduction with the same oracle calls and result. The
planar graph-homomorphism case is
`SymPlGH.GHStatement.isTuringHard_iff_structuredGHAdaptive`; the proof here is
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
open SymPlGH.GHStatement (adaptivePublicGHInput_to_framed_polytime
  adaptiveFramedGHInput_to_public_polytime
  ghAdaptiveTrace_eq_structured ghFieldAnswerToPublic ghFieldAnswerToPublic_run
    ghSourceBitsToStatement
  ghSourceBitsToStatement_run)

variable {Query : Type} (encode : Query → List Alphabet) (hinj : Function.Injective encode)
  (hinjList : Function.Injective (PlanarCounting.Statement.encodeList encode))
  (hwrapped : ∀ query, WrappedBracketWord (encode query))

include hinjList hwrapped in
/-- The public option word of a query batch parses to the structured optional
batch. -/
theorem publicOption_to_framed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeOption (encodeList encode))
      (optionBitEncoding (listBitEncoding (bitizedEncoding encode hinj))).encode
      (id : Option (List Query) → Option (List Query))) := by
  have htag := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness
      (encodeOption (encodeList encode))
      (encodeOption_injective (encodeList encode) hinjList)⟩
    ⟨AdaptiveOptionTagMachine.contractPublicOptionWitness
      (encodeList encode) hinjList⟩
  let parser := mapOptionProgram
    (bitizedStatementListToFramedProgram encode hinj hinjList hwrapped)
    ([] : List Query)
  have h := TM2OutputSize.comp_polytime_witnesses htag parser.polytime
  have hrun : parser.run = (id : Option (List Query) → Option (List Query)) := by
    funext decision
    cases decision <;> rfl
  rw [hrun] at h
  simpa [Function.comp_def, id] using h

variable (F : ExactFieldPresentation) {oracle : Query → F.K} {source : List Bool → ℕ}

include hinjList hwrapped in
/-- The public next-round machine as a structured fixed-field program. -/
def structuredNextProgram
    (initial : AdaptiveOracleReduction encode (encodeValue F) oracle source) :
    Program (List Bool × List (List F.K)) (Option (List Query))
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding)))
      (optionBitEncoding (listBitEncoding (bitizedEncoding encode hinj))) := by
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    (adaptiveFramedGHInput_to_public_polytime F)
    initial.nextPolynomialTime
  have hstructured := TM2OutputSize.comp_polytime_witnesses
    hpublic (publicOption_to_framed_polytime encode hinj hinjList hwrapped)
  have hrun : (id ∘ initial.next ∘ id) = initial.next := rfl
  rw [hrun] at hstructured
  exact Program.ofPolytime _ _ initial.next hstructured

theorem structuredNextProgram_run
    (initial : AdaptiveOracleReduction encode (encodeValue F) oracle source)
    (pair : List Bool × List (List F.K)) :
    (structuredNextProgram encode hinj hinjList hwrapped F initial).run pair =
      initial.next pair := rfl

/-- The public recovery machine as a structured fixed-field program. -/
def structuredRecoveryProgram
    (initial : AdaptiveOracleReduction encode (encodeValue F) oracle source) :
    Program (List Bool × List (List F.K)) ℕ
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding)))
      natBitEncoding := by
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    (adaptiveFramedGHInput_to_public_polytime F)
    initial.recoveryPolynomialTime
  have hnat : SymPlGH.Statement.encodeNat =
      PlanarCounting.Statement.encodeNat := rfl
  rw [← hnat] at hpublic
  have hstructured := TM2OutputSize.comp_polytime_witnesses
    hpublic ⟨statementToNaturalPolytimeWitness⟩
  have hrun : (id ∘ initial.recover ∘ id) = initial.recover := rfl
  rw [hrun] at hstructured
  exact Program.ofPolytime _ _ initial.recover hstructured

theorem structuredRecoveryProgram_run
    (initial : AdaptiveOracleReduction encode (encodeValue F) oracle source)
    (pair : List Bool × List (List F.K)) :
    (structuredRecoveryProgram encode F initial).run pair = initial.recover pair := rfl

theorem adaptiveInput_length (pair : List Bool × List (List F.K)) :
    (encodeAdaptiveInput (encodeValue F) pair).length =
      pair.1.length +
        (encodeList (encodeList (encodeValue F)) pair.2).length + 3 := by
  simp only [encodeAdaptiveInput, encodePair, encodeBits,
    List.length_append, List.length_cons, List.length_nil,
    List.length_map]
  omega

include hinjList hwrapped in
/-- Public query-word bounds give structured option-frame bounds. -/
theorem structured_query_bit_bound
    (initial : AdaptiveOracleReduction encode (encodeValue F) oracle source) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds < initial.roundPolynomial.eval (bitstringEncoding.size input) →
      (optionBitEncoding (listBitEncoding (bitizedEncoding encode hinj))).size
        (initial.next (input,
          SymPlGH.Reduction.Exact.adaptiveAnswerTrace
            initial.next oracle input rounds)) ≤
        bound.eval (bitstringEncoding.size input) := by
  obtain ⟨oldBound, hold⟩ := initial.queryLengthBound
  obtain ⟨machine⟩ := publicOption_to_framed_polytime encode hinj hinjList hwrapped
  let outputBound := Polynomial.X + machine.time *
    Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
  refine ⟨outputBound.comp oldBound, ?_⟩
  intro input round hround
  have hpublic := hold input round
    (by simpa only [bitstringEncoding_size] using hround)
  have hmachine := TM2OutputSize.witness_output_length_le
    machine (initial.next
      (input, PlanarCounting.Statement.adaptiveAnswerTrace
        initial.next oracle input round))
  rw [← ghAdaptiveTrace_eq_structured]
  calc
    _ ≤ outputBound.eval
          ((encodeOption (encodeList encode)
            (initial.next
              (input, PlanarCounting.Statement.adaptiveAnswerTrace
                initial.next oracle input round))).length) := by
          simpa only [outputBound, BitEncoding.size, id_eq,
            Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C,
            Nat.mul_comm] using hmachine
    _ ≤ outputBound.eval (oldBound.eval input.length) :=
      (polynomial_eval_mono outputBound) hpublic
    _ = (outputBound.comp oldBound).eval
        (bitstringEncoding.size input) := by
      simp only [Polynomial.eval_comp, bitstringEncoding_size]

/-- Public answer-history bounds give fixed-field framed-history bounds. -/
theorem structured_response_bit_bound
    (initial : AdaptiveOracleReduction encode (encodeValue F) oracle source) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds ≤ initial.roundPolynomial.eval (bitstringEncoding.size input) →
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding)).size
        (SymPlGH.Reduction.Exact.adaptiveAnswerTrace
          initial.next oracle input rounds) ≤
        bound.eval (bitstringEncoding.size input) := by
  obtain ⟨oldBound, hold⟩ := initial.responseLengthBound
  obtain ⟨machine⟩ := adaptivePublicGHInput_to_framed_polytime F
  let pairBound := Polynomial.X + machine.time *
    Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
  let inputBound := Polynomial.X + oldBound + 3
  refine ⟨pairBound.comp inputBound, ?_⟩
  intro input round hround
  let batches := PlanarCounting.Statement.adaptiveAnswerTrace
    initial.next oracle input round
  have hpublic := hold input round
    (by simpa only [bitstringEncoding_size] using hround)
  have hpairLength :
      (encodeAdaptiveInput (encodeValue F) (input, batches)).length ≤
      inputBound.eval input.length := by
    have hhistory :
        (encodeList (encodeList (encodeValue F)) batches).length ≤
          oldBound.eval input.length := by
      simpa only [batches] using hpublic
    rw [adaptiveInput_length]
    dsimp [inputBound]
    simp only [Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  have hmachine := TM2OutputSize.witness_output_length_le
    machine (input, batches)
  have hfield :
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding)).size
          batches ≤
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding))).size
            (input, batches) := by
    rw [prodBitEncoding_size]
    simp
  rw [← ghAdaptiveTrace_eq_structured]
  calc
    _ ≤ (prodBitEncoding bitstringEncoding
          (listBitEncoding (listBitEncoding
            (numberFieldEncoding F.planarHomBasis).toFinEncoding))).size
              (input, batches) := hfield
    _ ≤ pairBound.eval
          ((encodeAdaptiveInput (encodeValue F) (input, batches)).length) := by
          change
            ((prodBitEncoding bitstringEncoding
                (listBitEncoding (listBitEncoding
                  (numberFieldEncoding F.planarHomBasis).toFinEncoding))).encode
              (input, batches)).length ≤
              pairBound.eval
                ((encodeAdaptiveInput (encodeValue F) (input, batches)).length)
          simpa only [id_eq,
            pairBound, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_C, Nat.mul_comm] using hmachine
    _ ≤ pairBound.eval (inputBound.eval input.length) :=
      (polynomial_eval_mono pairBound) hpairLength
    _ = (pairBound.comp inputBound).eval
        (bitstringEncoding.size input) := by
      simp only [Polynomial.eval_comp, bitstringEncoding_size]

include hinjList hwrapped in
/-- A public adaptive reduction is a structured adaptive reduction with the
same oracle calls and source result. -/
def AdaptiveOracleReduction.toStructured
    (initial : AdaptiveOracleReduction encode (encodeValue F) oracle source) :
    StructuredAdaptive encode hinj F source oracle where
  toAdaptiveFiniteQuery := {
    next := initial.next
    recover := initial.recover
    rounds := fun input => initial.roundPolynomial.eval input.length
    correct := by
      intro input
      rw [← ghAdaptiveTrace_eq_structured]
      exact initial.correct input
  }
  roundPolynomial := initial.roundPolynomial
  rounds_eq := by
    intro input
    simp only [bitstringEncoding_size]
  nextProgram := structuredNextProgram encode hinj hinjList hwrapped F initial
  nextProgram_run := structuredNextProgram_run encode hinj hinjList hwrapped F initial
  recoveryProgram := structuredRecoveryProgram encode F initial
  recoveryProgram_run := structuredRecoveryProgram_run encode F initial
  queryBitBound := structured_query_bit_bound encode hinj hinjList hwrapped F initial
  responseBitBound := structured_response_bit_bound encode F initial

/-! ### A truth-table reduction as one adaptive round -/

/-- The single round of a truth-table reduction: its query batch. -/
def truthTableNext
    (initial : TruthTableReduction encode (encodeValue F) oracle source)
    (pair : List Bool × List (List F.K)) : Option (List Query) :=
  some (initial.queries pair.1)

include hinj hwrapped in
theorem TruthTableReduction.adaptiveNext_polytime
    (initial : TruthTableReduction encode (encodeValue F) oracle source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput (encodeValue F))
      (encodeOption (encodeList encode))
      (truthTableNext encode F initial)) := by
  let fieldBits := (numberFieldEncoding F.planarHomBasis).toFinEncoding
  let historyBits := listBitEncoding (listBitEncoding fieldBits)
  have hinput := adaptivePublicGHInput_to_framed_polytime F
  have hfirst := TM2OutputSize.comp_polytime_witnesses
    hinput (projectFirst bitstringEncoding historyBits).polytime
  have hsource : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode encodeBits
      (id : List Bool → List Bool)) := by
    let witness := encodeBitsPolytimeWitness
    refine ⟨{ witness with outputsFun := ?_ }⟩
    intro bits
    have hcode : SymPlGH.Statement.encodeBits = encodeBits := rfl
    simpa only [bitstringEncoding_encode, hcode, id_eq] using
      witness.outputsFun bits
  have hqueries := TM2OutputSize.comp_polytime_witnesses
    (TM2OutputSize.comp_polytime_witnesses hfirst hsource)
    initial.queriesPolynomialTime
  have hframed := TM2OutputSize.comp_polytime_witnesses
    hqueries (statement_wrapped_list_to_framed_polynomial_time encode hinj hwrapped)
  let queryBits := listBitEncoding (bitizedEncoding encode hinj)
  have hsome := TM2OutputSize.comp_polytime_witnesses
    hframed (optionSome queryBits).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hsome (structuredOption_to_public_polytime encode hinj)
  have hfun :
      (id ∘ (optionSome queryBits).run ∘ id ∘ initial.queries ∘
        id ∘ (projectFirst bitstringEncoding historyBits).run ∘ id) =
        truthTableNext encode F initial := by
    funext pair
    rfl
  rw [hfun] at hpublic
  exact hpublic

/-- The recovery of a truth-table reduction read on the first answer batch. -/
def truthTableRecover
    (initial : TruthTableReduction encode (encodeValue F) oracle source)
    (pair : List Bool × List (List F.K)) : ℕ :=
  initial.recover (pair.1, pair.2.headD [])

/-- The first batch of a framed answer history. -/
def firstAnswerBatch :
    Program (List (List F.K)) (List F.K)
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding))
      (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding) := by
  let valueBits := (numberFieldEncoding F.planarHomBasis).toFinEncoding
  let batchBits := listBitEncoding valueBits
  let historyBits := listBitEncoding batchBits
  let address :=
    (constant historyBits natBitEncoding 0).fanout
      (Program.identity historyBits)
  exact (selectFramedListGetD batchBits []).comp address

theorem firstAnswerBatch_run (batches : List (List F.K)) :
    (firstAnswerBatch F).run batches = batches.headD [] := by
  change batches[0]?.getD [] = batches.headD []
  cases batches <;> rfl

/-- The truth-table recovery as a structured program. -/
def truthTableRecoveryCore
    (initial : TruthTableReduction encode (encodeValue F) oracle source) :
    Program (List Bool × List (List F.K)) ℕ
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding)))
      (bitizedEncoding SymPlGH.Statement.encodeNat
        SymPlGH.Statement.encodeNat_injective) := by
  let Q := F.toValueCodecPresentation
  let publicBits := valueBitEncoding Q
  let selected := (firstAnswerBatch F).mapSecond bitstringEncoding
  let recoded := ((mapFramedList (ghFieldAnswerToPublic F)).mapSecond
    bitstringEncoding).comp selected
  let sourceRecoded := (ghSourceBitsToStatement.mapFirst
    (listBitEncoding publicBits)).comp recoded
  have hvalue : SymPlGH.Statement.encodeValue Q = encodeValue F := by
    funext value
    exact F.toValueCodecPresentation_encodeValue value
  have hinput :
      (SymPlGH.Statement.encodePair
        SymPlGH.Statement.encodeBits
        (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeValue Q))) =
      PlanarCounting.Statement.encodeRecoveryInput (encodeValue F) := by
    rw [hvalue]
    rfl
  have houtput : SymPlGH.Statement.encodeNat = encodeNat := rfl
  have hrecover : Nonempty (Turing.TM2ComputableInPolyTime
      (SymPlGH.Statement.encodePair
        SymPlGH.Statement.encodeBits
        (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeValue Q)))
      SymPlGH.Statement.encodeNat initial.recover) := by
    rw [hinput, houtput]
    exact initial.recoveryPolynomialTime
  let core := publicRecoveryProgram
    SymPlGH.Statement.encodeBits
    (SymPlGH.Statement.encodeValue Q)
    SymPlGH.Statement.encodeNat
    SymPlGH.Statement.encodeBits_injective
    (SymPlGH.Statement.encodeValue_injective Q)
    (SymPlGH.Statement.encodeValueList_injective Q)
    SymPlGH.Statement.encodeNat_injective
    initial.recover hrecover
  exact core.comp sourceRecoded

theorem truthTableRecoveryCore_run
    (initial : TruthTableReduction encode (encodeValue F) oracle source)
    (pair : List Bool × List (List F.K)) :
    (truthTableRecoveryCore encode F initial).run pair =
      truthTableRecover encode F initial pair := by
  change initial.recover
    ((ghSourceBitsToStatement).run pair.1,
      ((firstAnswerBatch F).run pair.2).map
        (ghFieldAnswerToPublic F).run) =
      initial.recover (pair.1, pair.2.headD [])
  have hmap : (pair.2.headD []).map
      (ghFieldAnswerToPublic F).run = pair.2.headD [] := by
    have hf : (ghFieldAnswerToPublic F).run = id := by
      funext value
      exact ghFieldAnswerToPublic_run F value
    rw [hf]
    simp
  simp only [firstAnswerBatch_run, ghSourceBitsToStatement_run, hmap]

theorem TruthTableReduction.adaptiveRecovery_polytime
    (initial : TruthTableReduction encode (encodeValue F) oracle source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput (encodeValue F))
      encodeNat (truthTableRecover encode F initial)) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime F
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput (truthTableRecoveryCore encode F initial).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses hcore
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness
      SymPlGH.Statement.encodeNat⟩
  have hrun : (truthTableRecoveryCore encode F initial).run =
      truthTableRecover encode F initial := by
    funext pair
    exact truthTableRecoveryCore_run encode F initial pair
  have hfun : (id ∘ (truthTableRecoveryCore encode F initial).run ∘ id) =
      truthTableRecover encode F initial := by
    funext pair
    simp only [Function.comp_apply, id_eq, hrun]
  rw [hfun] at hpublic
  obtain ⟨machine⟩ := hpublic
  refine ⟨{ machine with outputsFun := ?_ }⟩
  intro pair
  have hnat : SymPlGH.Statement.encodeNat
      (truthTableRecover encode F initial pair) =
      encodeNat (truthTableRecover encode F initial pair) := rfl
  simpa only [hnat] using machine.outputsFun pair

include hinj hwrapped in
/-- A public truth-table reduction is a public adaptive reduction with one
round. -/
def TruthTableReduction.toAdaptiveOracleReduction
    (initial : TruthTableReduction encode (encodeValue F) oracle source) :
    AdaptiveOracleReduction encode (encodeValue F) oracle source where
  next := truthTableNext encode F initial
  recover := truthTableRecover encode F initial
  roundPolynomial := 1
  nextPolynomialTime :=
    TruthTableReduction.adaptiveNext_polytime encode hinj hwrapped F initial
  recoveryPolynomialTime :=
    TruthTableReduction.adaptiveRecovery_polytime encode F initial
  queryLengthBound := by
    obtain ⟨oldBound, hold⟩ := initial.queryLengthBound
    refine ⟨oldBound + 1, ?_⟩
    intro input round _
    have h := hold input
    simp only [truthTableNext, encodeOption, List.length_cons]
    have hsource : (encodeBits input).length = input.length := by
      simp [encodeBits]
    rw [hsource] at h
    simpa only [Polynomial.eval_add, Polynomial.eval_one] using
      Nat.add_le_add_right h 1
  responseLengthBound := by
    obtain ⟨oldBound, hold⟩ := initial.responseLengthBound
    refine ⟨oldBound + 3, ?_⟩
    intro input round hround
    have hsource : (encodeBits input).length = input.length := by
      simp [encodeBits]
    have h := hold input
    rw [hsource] at h
    have hround' : round ≤ 1 := by
      simpa using hround
    interval_cases round
    · simp [PlanarCounting.Statement.adaptiveAnswerTrace, encodeList,
        Polynomial.eval_add, Polynomial.eval_ofNat]
    · have htrace : PlanarCounting.Statement.adaptiveAnswerTrace
          (truthTableNext encode F initial) oracle input 1 =
            [(initial.queries input).map oracle] := rfl
      rw [htrace]
      have hlength :
          (encodeList (encodeList (encodeValue F))
            [(initial.queries input).map oracle]).length =
            (encodeList (encodeValue F)
              ((initial.queries input).map oracle)).length + 3 := by
        simp [encodeList]
      rw [hlength]
      simpa only [Polynomial.eval_add, Polynomial.eval_ofNat]
        using Nat.add_le_add_right h 3
  correct := by
    intro input
    have htrace : PlanarCounting.Statement.adaptiveAnswerTrace
        (truthTableNext encode F initial) oracle input 1 =
          [(initial.queries input).map oracle] := rfl
    simpa only [Polynomial.eval_one, htrace,
      truthTableRecover, List.headD_cons] using initial.correct input

include hinjList hwrapped in
/-- Public Turing hardness of the oracle gives structured adaptive reductions
from every counting problem. -/
theorem structuredAdaptive_of_isTuringHard
    (hard : PlanarCounting.Statement.IsTuringHard encode (encodeValue F) oracle) :
    ∀ problem : CountingProblem,
      Nonempty (StructuredAdaptive encode hinj F problem.count oracle) := by
  intro problem
  rcases hard problem with ⟨⟨table⟩⟩ | ⟨⟨adaptive⟩⟩
  · exact ⟨AdaptiveOracleReduction.toStructured encode hinj hinjList hwrapped F
      (TruthTableReduction.toAdaptiveOracleReduction encode hinj hwrapped F table)⟩
  · exact ⟨AdaptiveOracleReduction.toStructured encode hinj hinjList hwrapped F adaptive⟩

include hinjList hwrapped in
/-- **Public and structured hardness agree** for any query word that is
injective, injective on bracketed lists and wrapped in one bracket pair. -/
theorem isTuringHard_iff_structuredAdaptive :
    PlanarCounting.Statement.IsTuringHard encode (encodeValue F) oracle ↔
      ∀ problem : CountingProblem,
        Nonempty (StructuredAdaptive encode hinj F problem.count oracle) :=
  ⟨structuredAdaptive_of_isTuringHard encode hinj hinjList hwrapped F,
    isTuringHard_of_structuredAdaptive encode hinj F⟩

end SymPlGH.Paper
