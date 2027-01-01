module

public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveEncodingInjective
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Standard-TM2 parsing of an adaptive challenge input

The public input is a bracketed pair containing the source bits and a
list of exact-answer batches. A physical pair scanner separates the
two fields. Two physical list scanners then convert the nested public
answer word to Boolean frames, while the source bits are unbitized.
The resulting machine is polynomial time in the public input length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Convert the bitized statement code of a source Boolean word to its
literal Boolean-word encoding. -/
private noncomputable def adaptiveSourceToRaw :
    Program (List Bool) (List Bool)
      statementBitsBitEncoding bitstringEncoding := by
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        statementBitsBitEncoding.encode bitstringEncoding.encode
        (id : List Bool → List Bool)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        encodeBits encodeBits_injective⟩
      ⟨decodeBitsPolytimeWitness⟩
    have hencoding : bitstringEncoding.encode =
        (id : List Bool → List Bool) :=
      funext bitstringEncoding_encode
    rw [hencoding]
    simpa [statementBitsBitEncoding, Function.comp_def] using h
  exact Program.ofPolytime statementBitsBitEncoding
    bitstringEncoding id hmachine

private theorem adaptiveSourceToRaw_run (input : List Bool) :
    (adaptiveSourceToRaw).run input = input := rfl

/-- Parse both bracketed list layers of an exact answer history into
the structured reduction's nested Boolean frames. -/
noncomputable def adaptiveNestedAnswersParser :
    Program (List (List P.K)) (List (List P.K))
      (bitizedEncoding (encodeList (encodeList (encodeValue P)))
        (encodeAdaptiveAnswerTrace_injective P))
      (listBitEncoding (listBitEncoding (valueBitEncoding P))) := by
  let inner := bitizedStatementListToFramedProgram
    (encodeValue P) (encodeValue_injective P)
    (encodeValueList_injective P) (wrapped_encodeValue P)
  let outer := bitizedStatementListToFramedProgram
    (encodeList (encodeValue P)) (encodeValueList_injective P)
    (encodeAdaptiveAnswerTrace_injective P)
    (by
      intro values
      apply wrapped_encodeList
      intro value _
      exact bracketWord_encodeValue P value)
  exact (mapFramedList inner).comp outer

/-- The nested answers parser returns the batches unchanged. -/
@[simp] theorem adaptiveNestedAnswersParser_run
    (batches : List (List P.K)) :
    (adaptiveNestedAnswersParser P).run batches = batches := by
  change (List.map id batches) = batches
  simp

/-- Parse a complete public source/history word to the precise
structured input encoding, preserving its semantic pair. -/
theorem adaptivePublicInput_to_framed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput P)
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding (valueBitEncoding P)))).encode
      (id : List Bool × List (List P.K) →
        List Bool × List (List P.K))) := by
  let nestedWord := encodeList (encodeList (encodeValue P))
  let nestedBits := bitizedEncoding nestedWord
    (encodeAdaptiveAnswerTrace_injective P)
  let pairBits := prodBitEncoding statementBitsBitEncoding nestedBits
  let targetBits := prodBitEncoding bitstringEncoding
    (listBitEncoding (listBitEncoding (valueBitEncoding P)))
  let parser : Program
      (List Bool × List (List P.K)) (List Bool × List (List P.K))
      pairBits targetBits :=
    ((adaptiveNestedAnswersParser P).mapSecond bitstringEncoding).comp
      ((adaptiveSourceToRaw).mapFirst nestedBits)
  have hpair : Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput P) pairBits.encode
      (id : List Bool × List (List P.K) →
        List Bool × List (List P.K))) := by
    have hnoComma (bits : List Bool) (symbol : Alphabet)
        (hmem : symbol ∈ encodeBits bits) : symbol ≠ .comma := by
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hmem
      cases bit <;> decide
    exact ⟨PublicPairUnpacker.pairPolytimeWitness
      encodeBits nestedWord encodeBits_injective
      (encodeAdaptiveAnswerTrace_injective P) hnoComma⟩
  have hrun : parser.run =
      (id : List Bool × List (List P.K) →
        List Bool × List (List P.K)) := by
    funext pair
    rcases pair with ⟨bits, batches⟩
    simp [parser, Program.comp_run, Program.mapFirst_run,
      Program.mapSecond_run, adaptiveSourceToRaw_run,
      adaptiveNestedAnswersParser_run]
  have h := TM2OutputSize.comp_polytime_witnesses hpair parser.polytime
  rw [hrun] at h
  simpa [nestedWord, nestedBits, pairBits, targetBits,
    encodeAdaptiveInput, Function.comp_def, id] using h

end SymPlGH.Bridge
