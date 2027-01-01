module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinningReduction
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Bridge.ChallengeRecoveryPairMachine.Run
public import SymPlGH.Reduction.EncodedFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Public six-symbol graph-matrix pinning reduction

This file transports the checked Boolean graph-code machines to the
literal `Alphabet` words used by `EncodedFiniteQuery`. The graph
query code wraps its dimension-witnessed Boolean word in one public
pair with an empty second field. The wrapper makes each query a
balanced bracket word for generic encoded-reduction composition; the
source code remains comma-free for recovery-pair parsing.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Comma-free public code of a connected positive source graph. -/
noncomputable def encodeConnectedGraph
    (input : ConnectedPositiveCode) : List Alphabet :=
  encodeBits (connectedPositiveBitEncoding.encode input)

/-- Wrapped public code of a checked target graph. The second bit
field is empty; all graph information is in the first field. -/
def encodeGraph (code : Code) : List Alphabet :=
  encodeBitPair (bitEncoding.encode code, [])

/-- The encoding of connected graphs is injective. -/
theorem encodeConnectedGraph_injective :
    Function.Injective encodeConnectedGraph := by
  intro first second h
  have hbits := encodeBits_injective h
  have hdecode := congrArg connectedPositiveBitEncoding.decode hbits
  simpa [encodeConnectedGraph] using hdecode

/-- The graph encoding is injective. -/
theorem encodeGraph_injective : Function.Injective encodeGraph := by
  intro first second h
  have hpair := encodeBitPair_injective h
  have hbits : bitEncoding.encode first = bitEncoding.encode second :=
    congrArg Prod.fst hpair
  have hdecode := congrArg bitEncoding.decode hbits
  simpa using hdecode

/-- The encoding of a connected graph contains no comma. -/
theorem encodeConnectedGraph_noComma (input : ConnectedPositiveCode)
    (symbol : Alphabet) (hmem : symbol ∈ encodeConnectedGraph input) :
    symbol ≠ .comma := by
  obtain ⟨bit, _hbit, rfl⟩ := List.mem_map.mp hmem
  cases bit <;> decide

noncomputable def connectedSourceToRaw :
    Program ConnectedPositiveCode ConnectedPositiveCode
      (bitizedEncoding encodeConnectedGraph
        encodeConnectedGraph_injective)
      connectedPositiveBitEncoding := by
  have hfirst : Nonempty (Turing.TM2ComputableInPolyTime
      (bitizedEncoding encodeConnectedGraph
        encodeConnectedGraph_injective).encode
      encodeConnectedGraph
      (id : ConnectedPositiveCode → ConnectedPositiveCode)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodeConnectedGraph encodeConnectedGraph_injective⟩
  have hsecond : Nonempty (Turing.TM2ComputableInPolyTime
      encodeConnectedGraph
      connectedPositiveBitEncoding.encode
      (id : ConnectedPositiveCode → ConnectedPositiveCode)) := by
    refine ⟨{ decodeBitsPolytimeWitness with outputsFun := ?_ }⟩
    intro input
    simpa [encodeConnectedGraph] using
      decodeBitsPolytimeWitness.outputsFun
        (connectedPositiveBitEncoding.encode input)
  have h := TM2OutputSize.comp_polytime_witnesses hfirst hsecond
  exact Program.ofPolytime _ _ id h

/-- The raw source program returns its input code unchanged. -/
@[simp] theorem connectedSourceToRaw_run
    (input : ConnectedPositiveCode) :
    connectedSourceToRaw.run input = input := rfl

/-- Retag a raw Boolean word and serialize its public pair with an
empty second field, keeping the semantic pair available to the
representation-level compiler. -/
noncomputable def bitPairBitizerProgram :
    Program (List Bool × List Bool) (List Bool × List Bool)
      (prodBitEncoding statementBitsBitEncoding
        statementBitsBitEncoding)
      (bitizedEncoding encodeBitPair encodeBitPair_injective) := by
  let witness := RecoveryPairMachine.pairWitness
  have hpoly : PolytimeComputable
      (prodBitEncoding statementBitsBitEncoding
        statementBitsBitEncoding)
      (bitizedEncoding encodeBitPair encodeBitPair_injective)
      (id : List Bool × List Bool → List Bool × List Bool) := by
    refine ⟨{
      tm := witness.tm
      inputAlphabet := witness.inputAlphabet
      outputAlphabet := witness.outputAlphabet
      time := witness.time
      outputsFun := ?_
    }⟩
    intro pair
    simpa [statementBitsBitEncoding, encodeBitPair, encodePair,
      bitizedEncoding, prodBitEncoding_encode,
      encodeAlphabetWord_length, id] using
      witness.outputsFun (encodeBits pair.1, encodeBits pair.2)
  exact Program.ofPolytime _ _ id hpoly

/-- The standard machine translating a graph's dimension-witnessed
Boolean word to its bitized wrapped public query word. -/
noncomputable def graphToPublicBitized :
    Program Code Code bitEncoding
      (bitizedEncoding encodeGraph encodeGraph_injective) := by
  let bits : Program Code (List Bool) bitEncoding bitstringEncoding :=
    Program.ofPolytime _ _ bitEncoding.encode
      (PolytimeComputable.transport_encoding
        (inputMap := bitEncoding.encode)
        (function := bitEncoding.encode)
        (raw := identity_polytime bitstringEncoding)
        (by intro _; rfl) (by intro _; rfl))
  have hretag : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode statementBitsBitEncoding.encode
      (id : List Bool → List Bool)) := by
    have hraw : Nonempty (Turing.TM2ComputableInPolyTime
        bitstringEncoding.encode encodeBits
        (id : List Bool → List Bool)) := by
      refine ⟨{ encodeBitsPolytimeWitness with outputsFun := ?_ }⟩
      intro word
      simpa using encodeBitsPolytimeWitness.outputsFun word
    have hbitize :=
      AlphabetMachine.bitizeOutputWitness
        encodeBits encodeBits_injective
    simpa [statementBitsBitEncoding, Function.comp_def] using
      (TM2OutputSize.comp_polytime_witnesses hraw ⟨hbitize⟩)
  let retag : Program (List Bool) (List Bool)
      bitstringEncoding statementBitsBitEncoding :=
    Program.ofPolytime _ _ id hretag
  let sourceBits := retag.comp bits
  let empty := constant bitEncoding statementBitsBitEncoding
    ([] : List Bool)
  let pair := sourceBits.fanout empty
  have hpoly : PolytimeComputable bitEncoding
      (bitizedEncoding encodeGraph encodeGraph_injective)
      (id : Code → Code) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := id)
      (raw := (bitPairBitizerProgram.comp pair).polytime)
    · intro code; rfl
    · intro code
      change encodeAlphabetWord
        (encodeBitPair (bitEncoding.encode code, [])) =
        encodeAlphabetWord (encodeGraph code)
      rfl
  exact Program.ofPolytime _ _ id hpoly

/-- The bitized public program returns its input code unchanged. -/
@[simp] theorem graphToPublicBitized_run (code : Code) :
    graphToPublicBitized.run code = code := rfl

/-- Any checked connected-graph structured query program has a
literal public six-symbol query-list TM2 under the wrapped graph code. -/
theorem connectedGraphStructured_publicQueries_polytime
    {d : ℕ} (P : Presentation d) (M : Fin d → Fin d → P.K)
    {source : ConnectedPositiveCode → P.K}
    (reduction : StructuredFiniteQuery connectedPositiveBitEncoding
      bitEncoding P.bitEncoding P.bitEncoding source (value M)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeConnectedGraph (encodeList encodeGraph)
      reduction.queries) := by
  have hsource : Nonempty (Turing.TM2ComputableInPolyTime
      encodeConnectedGraph
      connectedPositiveBitEncoding.encode
      (id : ConnectedPositiveCode → ConnectedPositiveCode)) := by
    refine ⟨{ decodeBitsPolytimeWitness with outputsFun := ?_ }⟩
    intro input
    simpa [encodeConnectedGraph] using
      decodeBitsPolytimeWitness.outputsFun
        (connectedPositiveBitEncoding.encode input)
  have hraw := TM2OutputSize.comp_polytime_witnesses
    hsource reduction.queryProgram.polytime
  let mapper := mapFramedList graphToPublicBitized
  have hmapped := TM2OutputSize.comp_polytime_witnesses
    hraw mapper.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hmapped
    (framed_list_to_statement_polynomial_time
      (bitizedEncoding encodeGraph encodeGraph_injective)
      encodeGraph (fun _ => rfl))
  have hrun : reduction.queryProgram.run = reduction.queries :=
    funext reduction.queryProgram_run
  have hmap (input : ConnectedPositiveCode) :
      (reduction.queries input).map graphToPublicBitized.run =
        reduction.queries input := by
    change (reduction.queries input).map (id : Code → Code) =
      reduction.queries input
    simp
  simpa [Function.comp_def, mapper, hrun, hmap] using hpublic

/-- Extract an explicit polynomial public query-transcript bound from
the constructed standard machine for any connected-graph source. -/
theorem connectedGraphStructured_publicQueryLengthBound
    {d : ℕ} (P : Presentation d) (M : Fin d → Fin d → P.K)
    {source : ConnectedPositiveCode → P.K}
    (reduction : StructuredFiniteQuery connectedPositiveBitEncoding
      bitEncoding P.bitEncoding P.bitEncoding source (value M)) :
    ∃ bound : Polynomial ℕ, ∀ input : ConnectedPositiveCode,
      (encodeList encodeGraph
        (reduction.queries input)).length ≤
        bound.eval (encodeConnectedGraph input).length := by
  obtain ⟨witness⟩ :=
    connectedGraphStructured_publicQueries_polytime P M reduction
  exact ⟨Polynomial.X + witness.time *
    Polynomial.C (TM2OutputSize.machinePushBudget witness.tm),
    fun input => by
      simpa using TM2OutputSize.witness_output_length_le
        witness input⟩

/-- The public pair scanner, wrapped answer-list parser and exact
coordinate arithmetic implement recovery for any supplied connected
structured graph reduction under the literal six-symbol encodings. -/
theorem connectedGraphStructured_publicRecovery_polytime
    {d : ℕ} (P : Presentation d) (M : Fin d → Fin d → P.K)
    {source : ConnectedPositiveCode → P.K}
    (reduction : StructuredFiniteQuery connectedPositiveBitEncoding
      bitEncoding P.bitEncoding P.bitEncoding source (value M)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeConnectedGraph
        (encodeList (encodeValue P)))
      (encodeValue P)
      (fun pair => reduction.recover pair.1 pair.2)) := by
  let sourceBits := bitizedEncoding encodeConnectedGraph
    encodeConnectedGraph_injective
  let valueBits := valueBitEncoding P
  let wholeAnswers := answerListBitEncoding P
  let framedAnswers := listBitEncoding valueBits
  let parser : Program (List P.K) (List P.K)
      wholeAnswers framedAnswers :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P) (wrapped_encodeValue P)
  let pairParser := parser.mapSecond sourceBits
  have hpairParser : pairParser.run =
      (id : ConnectedPositiveCode × List P.K →
        ConnectedPositiveCode × List P.K) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    rfl
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeConnectedGraph
        (encodeList (encodeValue P)))
      (prodBitEncoding sourceBits framedAnswers).encode
      (id : ConnectedPositiveCode × List P.K →
        ConnectedPositiveCode × List P.K)) := by
    have hphysical := PublicPairUnpacker.pairPolytimeWitness
      encodeConnectedGraph (encodeList (encodeValue P))
      encodeConnectedGraph_injective
      (encodeValueList_injective P)
      encodeConnectedGraph_noComma
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨hphysical⟩ pairParser.polytime
    rw [hpairParser] at h
    simpa [sourceBits, wholeAnswers,
      Function.comp_def, id] using h
  let rawSource := connectedSourceToRaw.mapFirst framedAnswers
  let adapters := presentation_value_encoding_adapters P
  let rawAnswers :=
    (mapFramedList adapters.toCoordinatesProgram).mapSecond
      connectedPositiveBitEncoding
  have hraw := TM2OutputSize.comp_polytime_witnesses
    hinput rawSource.polytime
  have hcoordinates := TM2OutputSize.comp_polytime_witnesses
    hraw rawAnswers.polytime
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hcoordinates reduction.recoveryProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore (coordinates_to_statement_value_polytime P)
  have hrun (pair : ConnectedPositiveCode × List P.K) :
      reduction.recoveryProgram.run pair =
        reduction.recover pair.1 pair.2 :=
    reduction.recoveryProgram_run pair
  have hrawSource : rawSource.run =
      (id : ConnectedPositiveCode × List P.K →
        ConnectedPositiveCode × List P.K) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    rfl
  have hrawAnswers : rawAnswers.run =
      (id : ConnectedPositiveCode × List P.K →
        ConnectedPositiveCode × List P.K) := by
    funext pair
    rcases pair with ⟨input, answers⟩
    simp [rawAnswers,
      ValueEncodingAdapters.toCoordinatesProgram]
  have hfun : reduction.recoveryProgram.run =
      (fun pair => reduction.recover pair.1 pair.2) :=
    funext hrun
  simpa [Function.comp_def, hrawSource, hrawAnswers,
    hfun] using hpublic

/-- The encoding of a graph has length three plus its bit size. -/
@[simp] theorem encodeGraph_length (code : Code) :
    (encodeGraph code).length =
      3 + bitEncoding.size code := by
  simp [encodeGraph, encodeBitPair_length, BitEncoding.size]

/-- One constant pays for each public answer word, its list separator
and the slope in the fixed-matrix affine height bound. -/
noncomputable def graphPublicResponseFactor {d : ℕ}
    (P : Presentation d) (M : Fin d → Fin d → P.K) : ℕ :=
  graphAnswerLengthConstant P M +
    graphAnswerLengthSlope P M + 1

/-- The official exact-value answer list is linearly bounded by the
official wrapped graph-query list. -/
theorem graphPublicResponseList_length_le {d : ℕ}
    (P : Presentation d) (M : Fin d → Fin d → P.K)
    (queries : List Code) :
    (encodeList (encodeValue P) (queries.map (value M))).length ≤
      graphPublicResponseFactor P M *
        (encodeList encodeGraph queries).length := by
  induction queries with
  | nil =>
      simp [encodeList_length, graphPublicResponseFactor]
  | cons query queries ih =>
      simp only [List.map_cons]
      rw [encodeList_length_cons, encodeList_length_cons]
      let C := graphPublicResponseFactor P M
      let A := graphAnswerLengthConstant P M
      let B := graphAnswerLengthSlope P M
      let q := (encodeGraph query).length
      let a := (encodeValue P (value M query)).length
      let tailAnswers :=
        (encodeList (encodeValue P)
          (queries.map (value M))).length
      let tailQueries := (encodeList encodeGraph queries).length
      have ha : a ≤ A + B * q := by
        have h := graphAnswerLength_le_affine P M query
        have hq : bitEncoding.size query ≤ q := by
          simp [q, encodeGraph_length]
        have hmul := Nat.mul_le_mul_left B hq
        change a ≤ A + B * bitEncoding.size query at h
        change B * bitEncoding.size query ≤ B * q at hmul
        omega
      have hB : B ≤ C := by
        change B ≤ A + B + 1
        omega
      have hA : 1 + A ≤ C := by
        change 1 + A ≤ A + B + 1
        omega
      have hmul := Nat.mul_le_mul_right q hB
      have hquery : 1 + a ≤ C * (1 + q) := by
        calc
          1 + a ≤ 1 + A + B * q := by omega
          _ ≤ C + C * q := by omega
          _ = C * (1 + q) := by ring
      have htail : tailAnswers ≤ C * tailQueries := ih
      calc
        1 + a + tailAnswers ≤
            C * (1 + q) + C * tailQueries :=
          Nat.add_le_add hquery htail
        _ = C * (1 + q + tailQueries) := by ring

/-- Exact response-transcript polynomial for any connected-graph
structured reduction with the fixed full-matrix target. -/
theorem connectedGraphStructured_publicResponseLengthBound
    {d : ℕ} (P : Presentation d) (M : Fin d → Fin d → P.K)
    {source : ConnectedPositiveCode → P.K}
    (reduction : StructuredFiniteQuery connectedPositiveBitEncoding
      bitEncoding P.bitEncoding P.bitEncoding source (value M)) :
    ∃ bound : Polynomial ℕ, ∀ input : ConnectedPositiveCode,
      (encodeList (encodeValue P)
        ((reduction.queries input).map (value M))).length ≤
        bound.eval (encodeConnectedGraph input).length := by
  obtain ⟨queryBound, hqueryBound⟩ :=
    connectedGraphStructured_publicQueryLengthBound P M reduction
  refine ⟨Polynomial.C (graphPublicResponseFactor P M) *
    queryBound, ?_⟩
  intro input
  calc
    _ ≤ graphPublicResponseFactor P M *
        (encodeList encodeGraph
          (reduction.queries input)).length :=
      graphPublicResponseList_length_le P M _
    _ ≤ graphPublicResponseFactor P M *
        queryBound.eval (encodeConnectedGraph input).length :=
      Nat.mul_le_mul_left _ (hqueryBound input)
    _ = (Polynomial.C (graphPublicResponseFactor P M) *
        queryBound).eval (encodeConnectedGraph input).length := by
      simp

/-- A public finite-query reduction from any checked connected-graph
structured reduction to the full fixed-matrix graph oracle. -/
noncomputable def connectedGraphStructuredEncodedFiniteQuery
    {d : ℕ} (P : Presentation d) (M : Fin d → Fin d → P.K)
    {source : ConnectedPositiveCode → P.K}
    (reduction : StructuredFiniteQuery connectedPositiveBitEncoding
      bitEncoding P.bitEncoding P.bitEncoding source (value M)) :
    EncodedFiniteQuery encodeConnectedGraph (encodeValue P)
      encodeGraph (encodeValue P) source (value M) where
  toFiniteQuery := reduction.toFiniteQuery
  queriesPolynomialTime :=
    connectedGraphStructured_publicQueries_polytime P M reduction
  recoveryPolynomialTime :=
    connectedGraphStructured_publicRecovery_polytime P M reduction
  queryLengthBound :=
    connectedGraphStructured_publicQueryLengthBound P M reduction
  responseLengthBound :=
    connectedGraphStructured_publicResponseLengthBound P M reduction

end SymPlGH.Problem.GraphMatrix
