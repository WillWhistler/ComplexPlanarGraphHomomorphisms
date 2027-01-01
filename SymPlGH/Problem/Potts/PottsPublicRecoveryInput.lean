module

public import SymPlGH.Problem.Potts.PottsRationalAnswerCodec
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Bridge.PublicPairUnpacker.Run

/-!
# Reading public Potts recovery inputs

The public source word and its flat answer list are parsed by physical
standard TM2 scanners. The resulting pair uses the source's raw Boolean
word and the fixed rational framed-list codec.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

private abbrev sourceBits :=
  bitizedEncoding encodeBits SymPlGH.Statement.encodeBits_injective
private abbrev answerListWord :=
  encodeList (encodeValue rationalExactField)

private theorem answerListWord_injective :
    Function.Injective answerListWord := by
  change Function.Injective
    (SymPlGH.Statement.encodeList
      (SymPlGH.Statement.encodeValue
        rationalExactField.toValueCodecPresentation))
  exact SymPlGH.Statement.encodeValueList_injective
    rationalExactField.toValueCodecPresentation

private abbrev answerListBits :=
  bitizedEncoding answerListWord answerListWord_injective
abbrev PottsPublicRecoveryInput.fieldBits :=
  PlanarHom.PottsCoefficientPrograms.fieldCode.toFinEncoding
open PottsPublicRecoveryInput
abbrev PottsPublicRecoveryInput.fieldRows := listBitEncoding fieldBits

private noncomputable def sourceReader :
    Program (List Bool) (List Bool) sourceBits bitstringEncoding := by
  have h := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodeBits SymPlGH.Statement.encodeBits_injective⟩
    ⟨decodeBitsPolytimeWitness⟩
  have hraw : Nonempty (Turing.TM2ComputableInPolyTime
      sourceBits.encode bitstringEncoding.encode
      (id : List Bool → List Bool)) := by
    have hcode : bitstringEncoding.encode =
        (id : List Bool → List Bool) :=
      funext bitstringEncoding_encode
    rw [hcode]
    simpa [sourceBits, Function.comp_def] using h
  exact Program.ofPolytime _ _ id hraw

private noncomputable def answerReader :
    Program (List ℚ) (List ℚ) answerListBits fieldRows := by
  have h := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      answerListWord answerListWord_injective⟩
    publicRationalAnswerList_to_sourceFramed_polytime
  have hraw : Nonempty (Turing.TM2ComputableInPolyTime
      answerListBits.encode fieldRows.encode
      (id : List ℚ → List ℚ)) := by
    simpa [answerListBits, answerListWord,
      Function.comp_def] using h
  exact Program.ofPolytime _ _ id hraw

/-- A standard polynomial-time TM2 reads the exact challenge recovery
input into the framed source/answer pair. -/
theorem pottsPublicRecoveryInput_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeRecoveryInput (encodeValue rationalExactField))
      (prodBitEncoding bitstringEncoding fieldRows).encode
      (id : List Bool × List ℚ → List Bool × List ℚ)) := by
  let pairBits := prodBitEncoding sourceBits answerListBits
  let parser := (answerReader.mapSecond bitstringEncoding).comp
    (sourceReader.mapFirst answerListBits)
  have hnoComma (bits : List Bool) (symbol : Alphabet)
      (hmem : symbol ∈ encodeBits bits) :
      symbol ≠ .comma := by
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hmem
    cases bit <;> decide
  have hpair : Nonempty (Turing.TM2ComputableInPolyTime
      (encodeRecoveryInput (encodeValue rationalExactField))
      pairBits.encode
      (id : List Bool × List ℚ → List Bool × List ℚ)) := by
    exact ⟨PublicPairUnpacker.pairPolytimeWitness
      encodeBits answerListWord
      SymPlGH.Statement.encodeBits_injective
      answerListWord_injective hnoComma⟩
  have hrun : parser.run =
      (id : List Bool × List ℚ → List Bool × List ℚ) := by
    funext pair
    rcases pair with ⟨bits, answers⟩
    rfl
  have h := TM2OutputSize.comp_polytime_witnesses hpair parser.polytime
  rw [hrun] at h
  simpa [pairBits, parser, encodeRecoveryInput,
    Function.comp_def, id] using h

end SymPlGH.GHStatement
