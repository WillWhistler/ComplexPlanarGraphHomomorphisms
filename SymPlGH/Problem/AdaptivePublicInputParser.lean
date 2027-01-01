module

public import SymPlGH.Problem.AdaptivePublicQuerySerializer
public import SymPlGH.Problem.Planar.PlanarHomAnswerReverse
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveInputProgram

/-!
# Public adaptive GH input parser

The challenge's input pairs source bits with a nested public answer history.
The physical pair and list scanners produce framed words. A fixed-field
answer reader then recodes each entry into the structured oracle's binary
number-field encoding.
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

/-- The adaptive input parser agrees with the value codec. -/
theorem adaptiveInput_eq_valueCodec
    (F : ExactFieldPresentation)
    (pair : List Bool × List (List F.K)) :
    SymPlGH.Statement.encodeAdaptiveInput
        F.toValueCodecPresentation pair =
      PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F) pair := by
  have hval : SymPlGH.Statement.encodeValue
        F.toValueCodecPresentation = encodeValue F := by
    funext x
    exact F.toValueCodecPresentation_encodeValue x
  simp only [SymPlGH.Statement.encodeAdaptiveInput,
    PlanarCounting.Statement.encodeAdaptiveInput, hval]
  rfl

/-- Convert one bitized public GH answer to the fixed-field binary word. -/
noncomputable def ghPublicAnswerReader
    (F : ExactFieldPresentation) :
    Program F.K F.K (valueBitEncoding F.toValueCodecPresentation)
      (numberFieldEncoding F.planarHomBasis).toFinEncoding := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      (valueBitEncoding F.toValueCodecPresentation).encode
      (encodeValue F) (id : F.K → F.K)) := by
    have h := AlphabetDecodeMachine.unbitizeInputWitness
      (SymPlGH.Statement.encodeValue F.toValueCodecPresentation)
      (SymPlGH.Statement.encodeValue_injective
        F.toValueCodecPresentation)
    refine ⟨{ h with outputsFun := ?_ }⟩
    intro value
    have hvalue : encodeValue F (id value) =
        SymPlGH.Statement.encodeValue
          F.toValueCodecPresentation (id value) :=
      (F.toValueCodecPresentation_encodeValue (id value)).symm
    simpa only [valueBitEncoding, bitizedEncoding_encode,
      hvalue] using h.outputsFun value
  have h := TM2OutputSize.comp_polytime_witnesses
    hdecode F.planar_hom_answer_reader
  exact Program.ofPolytime _ _ (id ∘ id)
    (by exact h)

/-- The answer reader returns the field value. -/
@[simp] theorem ghPublicAnswerReader_run
    (F : ExactFieldPresentation) (value : F.K) :
    (ghPublicAnswerReader F).run value = value := rfl

/-- Parse the public source/history word into the fixed-field history used
by a structured GH adaptive reduction. -/
theorem adaptivePublicGHInput_to_framed_polytime
    (F : ExactFieldPresentation) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F))
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding))).encode
      (id : List Bool × List (List F.K) →
        List Bool × List (List F.K))) := by
  let reader := ghPublicAnswerReader F
  let inner := mapFramedList reader
  let outer := mapFramedList inner
  let parser := outer.mapSecond bitstringEncoding
  have hbase :=
    SymPlGH.Bridge.adaptivePublicInput_to_framed_polytime
      F.toValueCodecPresentation
  have hcompose := TM2OutputSize.comp_polytime_witnesses
    hbase parser.polytime
  have hrun : parser.run =
      (id : List Bool × List (List F.K) →
        List Bool × List (List F.K)) := by
    funext pair
    rcases pair with ⟨bits, batches⟩
    change (bits, batches.map (fun row =>
      row.map (fun value => (ghPublicAnswerReader F).run value))) =
      (bits, batches)
    simp [ghPublicAnswerReader_run]
  rw [hrun] at hcompose
  have hcode : SymPlGH.Statement.encodeAdaptiveInput
      F.toValueCodecPresentation =
      PlanarCounting.Statement.encodeAdaptiveInput (encodeValue F) := by
    funext pair
    exact adaptiveInput_eq_valueCodec F pair
  obtain ⟨machine⟩ := hcompose
  refine ⟨{ machine with outputsFun := ?_ }⟩
  intro pair
  have hword := adaptiveInput_eq_valueCodec F pair
  convert machine.outputsFun pair using 1
  all_goals simp only [hword, id_eq] <;> rfl

end SymPlGH.GHStatement
