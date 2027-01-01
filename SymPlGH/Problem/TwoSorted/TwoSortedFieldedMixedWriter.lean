module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedMerge
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedTypedRecord
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import PlanarHom.UnaryNatConversionMachine

/-!
# Public fielded input to the source mixed-language word

The public parser separates graph and nested mark rows. Checked source
machines recode both, emit indexed unary occurrences and join them to
the intrinsic-shore graph. The output is the exact mixed-code word
whose evaluation equals the official fielded value.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

noncomputable section

private abbrev U := unaryNatBitEncoding
private abbrev N := natBitEncoding
private abbrev NN := prodBitEncoding N N
private abbrev LNN := listBitEncoding NN
private abbrev graphBits :=
  bitizedEncoding encodePlaneInput encodePlaneInput_injective
private abbrev rowsBits :=
  listBitEncoding (listBitEncoding natBitEncoding)
private abbrev sourceRows := BitEncoding.nat.list.list
private abbrev sourcePair := BitEncoding.nat.prod BitEncoding.nat
private abbrev recordSource := BitEncoding.ofLocal canonicalRecordBits

private theorem planeGraph_to_markedFP :
    FP (BitEncoding.ofLocal graphBits) MixedCode.encoding
      PlaneInput.markedMixedCode := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      graphBits.encode encodePlaneInput
      (id : PlaneInput → PlaneInput)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit PlaneInput.public_to_markedMixed_polytime

private theorem planeGraph_to_numericFP :
    FP (BitEncoding.ofLocal graphBits)
      (BitEncoding.ofLocal graphNumericEncoding)
      (fun graph : PlaneInput => graph.val) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      graphBits.encode encodePlaneInput
      (id : PlaneInput → PlaneInput)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have hpublic : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput graphNumericEncoding.encode
      (fun graph : PlaneInput => graph.val)) := by
    obtain ⟨machine⟩ := GraphCode.public_to_numeric_polytime
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := ?_
    }⟩
    intro graph
    simpa only [encodePlaneInput, id_eq] using
      machine.outputsFun graph.val
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit hpublic

private theorem numericGraph_leftCountFP :
    FP (BitEncoding.ofLocal graphNumericEncoding)
      BitEncoding.nat GraphCode.leftVertices := by
  let T := prodBitEncoding U (prodBitEncoding U LNN)
  have hleft : FP (BitEncoding.ofLocal T)
      (BitEncoding.ofLocal U) Prod.fst :=
    FP.ofLocalProgram (projectFirst U (prodBitEncoding U LNN))
  have hgraph : FP (BitEncoding.ofLocal graphNumericEncoding)
      (BitEncoding.ofLocal U) GraphCode.leftVertices := by
    have h := FP.transportInput
      (ea := BitEncoding.ofLocal graphNumericEncoding)
      (fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (by intro graph; rfl) hleft
    exact h.congr (by intro graph; rfl)
  exact (hgraph.comp PlanarHom.SourceUnaryRecode.fp_recode).comp
    PlanarHom.UnaryNatConversionMachine.fp_conversion

private def graphProjection :
    Program (PlaneInput × (MarkRows × MarkRows)) PlaneInput
      canonicalRecordBits graphBits :=
  projectFirst graphBits (prodBitEncoding rowsBits rowsBits)

private def marksProjection :
    Program (PlaneInput × (MarkRows × MarkRows))
      (MarkRows × MarkRows)
      canonicalRecordBits (prodBitEncoding rowsBits rowsBits) :=
  projectSecond graphBits (prodBitEncoding rowsBits rowsBits)

private def leftRowsProjection :
    Program (PlaneInput × (MarkRows × MarkRows)) MarkRows
      canonicalRecordBits rowsBits :=
  (projectFirst rowsBits rowsBits).comp marksProjection

private def rightRowsProjection :
    Program (PlaneInput × (MarkRows × MarkRows)) MarkRows
      canonicalRecordBits rowsBits :=
  (projectSecond rowsBits rowsBits).comp marksProjection

private theorem canonicalRecord_to_mixedFP
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    FP recordSource MixedCode.encoding
      (fun record : PlaneInput × (MarkRows × MarkRows) =>
        mergeFieldOccurrences
          (P.leftFields.length + P.rightFields.length)
          record.1.markedMixedCode
          (FieldedOccurrenceMachine.occurrences (0, 0) record.2.1)
          (FieldedOccurrenceMachine.occurrences
            (record.1.val.leftVertices, P.leftFields.length)
            record.2.2)) := by
  let graph := FP.ofLocalProgram graphProjection
  let marked := graph.comp planeGraph_to_markedFP
  let numeric := graph.comp planeGraph_to_numericFP
  let leftCount := numeric.comp numericGraph_leftCountFP
  let leftRows := (FP.ofLocalProgram leftRowsProjection).comp
    fieldedCanonicalRows_to_source
  let rightRows := (FP.ofLocalProgram rightRowsProjection).comp
    fieldedCanonicalRows_to_source
  let leftOffset := fp_const recordSource sourcePair (0, 0)
  let rightOffset := leftCount.pair
    (fp_const recordSource BitEncoding.nat P.leftFields.length)
  let left := (leftOffset.pair leftRows).comp
    FieldedOccurrenceMachine.fp_occurrences
  let right := (rightOffset.pair rightRows).comp
    FieldedOccurrenceMachine.fp_occurrences
  exact (marked.pair (left.pair right)).comp
    (fp_mergeFieldOccurrences
      (P.leftFields.length + P.rightFields.length))

/-- The literal fielded public word writes the exact fixed-language
mixed code in standard polynomial time. -/
theorem FieldedInput.public_to_fieldedMixed_polytime
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    FP (BitEncoding.ofLocal (fieldedInputBits P))
      MixedCode.encoding
      (fun input : FieldedInput P => input.fieldedMixedCode) := by
  have h := (FP.ofLocalProgram
    (fieldedCanonicalRecordProgram P)).comp
      (canonicalRecord_to_mixedFP P)
  refine h.congr ?_
  intro input
  simp only [Function.comp_apply,
    fieldedCanonicalRecordProgram_run,
    FieldedInput.publicRecord]
  rw [FieldedOccurrenceMachine.leftOccurrences_eq_numeric input,
    FieldedOccurrenceMachine.rightOccurrences_eq_numeric input]
  exact input.mergeFieldOccurrences_eq_fieldedMixedCode

end
end SymPlGH.TwoSorted
