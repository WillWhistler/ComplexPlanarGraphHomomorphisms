module

public import SymPlGH.Problem.AdaptivePublicReduction
public import SymPlGH.Bridge.ChallengeRecoveryPairMachine.Run
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters

/-!
# Structured GH histories in the public adaptive input word

The field answer writer converts every exact answer to rational-coordinate
symbols. Two physical list serializers and the physical pair writer then
produce the exact public source/history word accepted by an adaptive GH
reduction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

private noncomputable def ghPublicAnswerBatchWriter
    (F : ExactFieldPresentation) :
    Program (List F.K) (List F.K)
      (listBitEncoding (valueBitEncoding F.toValueCodecPresentation))
      (bitizedEncoding
        (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeValue F.toValueCodecPresentation))
        (SymPlGH.Statement.encodeValueList_injective
          F.toValueCodecPresentation)) := by
  let Q := F.toValueCodecPresentation
  let word := SymPlGH.Statement.encodeList
    (SymPlGH.Statement.encodeValue Q)
  have hraw := framed_list_to_statement_polynomial_time
    (valueBitEncoding Q) (SymPlGH.Statement.encodeValue Q)
    (fun _ => rfl)
  have hbit := TM2OutputSize.comp_polytime_witnesses hraw
    ⟨AlphabetMachine.bitizeOutputWitness word
      (SymPlGH.Statement.encodeValueList_injective Q)⟩
  exact Program.ofPolytime _ _ (id ∘ id) (by exact hbit)

private theorem ghPublicAnswerBatchWriter_run
    (F : ExactFieldPresentation) (batch : List F.K) :
    (ghPublicAnswerBatchWriter F).run batch = batch := rfl

private noncomputable def ghPublicAnswerHistoryWriter
    (F : ExactFieldPresentation) :
    Program (List (List F.K)) (List (List F.K))
      (listBitEncoding (listBitEncoding
        (valueBitEncoding F.toValueCodecPresentation)))
      (bitizedEncoding
        (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeList
            (SymPlGH.Statement.encodeValue
              F.toValueCodecPresentation)))
        (encodeAdaptiveAnswerTrace_injective
          F.toValueCodecPresentation)) := by
  let Q := F.toValueCodecPresentation
  let batchWord := SymPlGH.Statement.encodeList
    (SymPlGH.Statement.encodeValue Q)
  let batchBits := bitizedEncoding batchWord
    (SymPlGH.Statement.encodeValueList_injective Q)
  let nestedWord := SymPlGH.Statement.encodeList batchWord
  let batchMap := mapFramedList (ghPublicAnswerBatchWriter F)
  have hraw := framed_list_to_statement_polynomial_time
    batchBits batchWord (fun _ => rfl)
  have hbit := TM2OutputSize.comp_polytime_witnesses hraw
    ⟨AlphabetMachine.bitizeOutputWitness nestedWord
      (encodeAdaptiveAnswerTrace_injective Q)⟩
  let outer : Program
      (List (List F.K)) (List (List F.K))
      (listBitEncoding batchBits)
      (bitizedEncoding nestedWord
        (encodeAdaptiveAnswerTrace_injective Q)) :=
    Program.ofPolytime _ _ (id ∘ id) (by exact hbit)
  exact outer.comp batchMap

private theorem ghPublicAnswerHistoryWriter_run
    (F : ExactFieldPresentation) (batches : List (List F.K)) :
    (ghPublicAnswerHistoryWriter F).run batches = batches := by
  change batches.map (fun batch =>
    (ghPublicAnswerBatchWriter F).run batch) = batches
  simp [ghPublicAnswerBatchWriter_run]

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def ghSourceBitsToStatement :
    Program (List Bool) (List Bool)
      bitstringEncoding statementBitsBitEncoding := by
  have hraw : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode SymPlGH.Statement.encodeBits
      (id : List Bool → List Bool)) := by
    let witness := encodeBitsPolytimeWitness
    refine ⟨{ witness with outputsFun := ?_ }⟩
    intro bits
    simpa [bitstringEncoding_encode] using witness.outputsFun bits
  have hbit := TM2OutputSize.comp_polytime_witnesses hraw
    ⟨AlphabetMachine.bitizeOutputWitness
      SymPlGH.Statement.encodeBits
      SymPlGH.Statement.encodeBits_injective⟩
  exact Program.ofPolytime _ _ (id ∘ id) (by exact hbit)

/-- The input writer returns its input bits unchanged. -/
theorem ghSourceBitsToStatement_run
    (bits : List Bool) :
    ghSourceBitsToStatement.run bits = bits := rfl

private noncomputable def ghAdaptivePairBitizer
    (F : ExactFieldPresentation) :
    Program (List Bool × List (List F.K))
      (List Bool × List (List F.K))
      (prodBitEncoding statementBitsBitEncoding
        (bitizedEncoding
          (SymPlGH.Statement.encodeList
            (SymPlGH.Statement.encodeList
              (SymPlGH.Statement.encodeValue
                F.toValueCodecPresentation)))
          (encodeAdaptiveAnswerTrace_injective
            F.toValueCodecPresentation)))
      (bitizedEncoding
        (SymPlGH.Statement.encodeAdaptiveInput
          F.toValueCodecPresentation)
        (encodeAdaptiveInput_injective
          F.toValueCodecPresentation)) := by
  let Q := F.toValueCodecPresentation
  let nestedWord := SymPlGH.Statement.encodeList
    (SymPlGH.Statement.encodeList
      (SymPlGH.Statement.encodeValue Q))
  let witness := RecoveryPairMachine.pairWitness
  have hpoly : PolytimeComputable
      (prodBitEncoding statementBitsBitEncoding
        (bitizedEncoding nestedWord
          (encodeAdaptiveAnswerTrace_injective Q)))
      (bitizedEncoding (SymPlGH.Statement.encodeAdaptiveInput Q)
        (encodeAdaptiveInput_injective Q))
      (id : List Bool × List (List F.K) →
        List Bool × List (List F.K)) := by
    refine ⟨{ witness with outputsFun := ?_ }⟩
    intro pair
    have hcode : SymPlGH.Statement.encodeAdaptiveInput Q
        (id pair) =
        SymPlGH.Statement.encodePair id id
          (SymPlGH.Statement.encodeBits pair.1,
            nestedWord pair.2) := rfl
    convert witness.outputsFun
      (SymPlGH.Statement.encodeBits pair.1,
        nestedWord pair.2) using 1
    all_goals rfl
  exact Program.ofPolytime _ _ id hpoly

private theorem ghAdaptivePairBitizer_run
    (F : ExactFieldPresentation)
    (pair : List Bool × List (List F.K)) :
    (ghAdaptivePairBitizer F).run pair = pair := rfl

private noncomputable def ghAdaptiveInputToBitizedPublic
    (F : ExactFieldPresentation) :
    Program (List Bool × List (List F.K))
      (List Bool × List (List F.K))
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding)))
      (bitizedEncoding
        (SymPlGH.Statement.encodeAdaptiveInput
          F.toValueCodecPresentation)
        (encodeAdaptiveInput_injective
          F.toValueCodecPresentation)) := by
  let fieldBits := (numberFieldEncoding F.planarHomBasis).toFinEncoding
  let fieldHistory := listBitEncoding (listBitEncoding fieldBits)
  let toPublicHistory :=
    (ghPublicAnswerHistoryWriter F).comp
      (ghFieldHistoryToPublic F)
  let sourceStep := ghSourceBitsToStatement.mapFirst fieldHistory
  let historyStep := toPublicHistory.mapSecond statementBitsBitEncoding
  exact (ghAdaptivePairBitizer F).comp
    (historyStep.comp sourceStep)

private theorem ghAdaptiveInputToBitizedPublic_run
    (F : ExactFieldPresentation)
    (pair : List Bool × List (List F.K)) :
    (ghAdaptiveInputToBitizedPublic F).run pair = pair := by
  change (ghAdaptivePairBitizer F).run
    ((ghSourceBitsToStatement).run pair.1,
      (ghPublicAnswerHistoryWriter F).run
        ((ghFieldHistoryToPublic F).run pair.2)) = pair
  simp only [ghAdaptivePairBitizer_run,
    ghSourceBitsToStatement_run,
    ghPublicAnswerHistoryWriter_run,
    ghFieldHistoryToPublic_run]

/-- Convert the structured fixed-field source/history word to the exact
public GH adaptive input word in standard polynomial time. -/
theorem adaptiveFramedGHInput_to_public_polytime
    (F : ExactFieldPresentation) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding))).encode
      (PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F))
      (id : List Bool × List (List F.K) →
        List Bool × List (List F.K))) := by
  have h := TM2OutputSize.comp_polytime_witnesses
    (ghAdaptiveInputToBitizedPublic F).polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness
      (SymPlGH.Statement.encodeAdaptiveInput
        F.toValueCodecPresentation)⟩
  obtain ⟨machine⟩ := h
  refine ⟨{ machine with outputsFun := ?_ }⟩
  intro pair
  have hword := adaptiveInput_eq_valueCodec F pair
  have hfun : (id ∘ (ghAdaptiveInputToBitizedPublic F).run) pair =
      pair := by
    simpa only [Function.comp_apply, id_eq] using
      ghAdaptiveInputToBitizedPublic_run F pair
  have hmachine := machine.outputsFun pair
  convert hmachine using 1
  simp only [id_eq]
  rw [← hword]
  exact congrArg
    (fun p => some (List.map machine.outputAlphabet.invFun
      (SymPlGH.Statement.encodeAdaptiveInput
        F.toValueCodecPresentation p))) hfun.symm

end SymPlGH.GHStatement
