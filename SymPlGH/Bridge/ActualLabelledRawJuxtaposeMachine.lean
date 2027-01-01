module

public import SymPlGH.Bridge.ActualLabelledVerticalFoldMachine
public import SymPlGH.Diagram.RawDisjointComplexity
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Public raw labelled juxtaposition after a glued step

After one middle fold the metadata is a raw shape and opaque encoded
vertex-label words. This machine juxtaposes two such records directly,
making the output of one rectangular composition usable as input to
another. The words and shape are entirely supplied public data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable def rawDisjointProgram :
    Program (RawShapeCode × RawShapeCode) RawShapeCode
      RawShapeCode.disjointUnionInputBitEncoding
      RawShapeCode.bitEncoding where
  run := RawShapeCode.disjointUnionFromInput
  outputSize := RawShapeCode.disjointUnion_polynomialOutputSize
  polytime := RawShapeCode.disjointUnion_polytime

/-- A uniform standard-TM2 writer for disjoint union of two raw shapes
with separately supplied opaque vertex-label word lists. -/
noncomputable def paletteLabelRawJuxtaposeProgram :
    Program
      ((RawShapeCode × List (List Bool)) ×
        (RawShapeCode × List (List Bool)))
      (RawShapeCode × List (List Bool))
      (prodBitEncoding
        (prodBitEncoding RawShapeCode.bitEncoding
          (listBitEncoding bitstringEncoding))
        (prodBitEncoding RawShapeCode.bitEncoding
          (listBitEncoding bitstringEncoding)))
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) := by
  let rawEncoding := RawShapeCode.bitEncoding
  let wordsEncoding := listBitEncoding bitstringEncoding
  let recordEncoding := prodBitEncoding rawEncoding wordsEncoding
  let left := projectFirst recordEncoding recordEncoding
  let right := projectSecond recordEncoding recordEncoding
  let leftShape := (projectFirst rawEncoding wordsEncoding).comp left
  let rightShape := (projectFirst rawEncoding wordsEncoding).comp right
  let leftWords := (projectSecond rawEncoding wordsEncoding).comp left
  let rightWords := (projectSecond rawEncoding wordsEncoding).comp right
  let shapePair := leftShape.fanout rightShape
  let wordPair := leftWords.fanout rightWords
  let operation := rawDisjointProgram.parallel
    (appendFramedList bitstringEncoding)
  exact (operation.comp (shapePair.fanout wordPair)).transport
    (fun input =>
      (input.1.1.disjointUnion input.2.1,
        input.1.2 ++ input.2.2))
    (fun _ => rfl)

/-- The raw juxtaposition program computes the disjoint union of two raw labelled codes. -/
@[simp] theorem paletteLabelRawJuxtaposeProgram_run
    (first second : RawShapeCode × List (List Bool)) :
    paletteLabelRawJuxtaposeProgram.run (first, second) =
      (first.1.disjointUnion second.1, first.2 ++ second.2) := rfl

/-- The raw writer's output is exactly the certified fixed-palette
juxtaposition metadata, including the two vertex-label segments. -/
theorem paletteLabelRawJuxtaposeProgram_actual_run
    {F : Type} [Field F] {d m n : ℕ}
    {palette : Palette F d}
    {first : OrderedGadget F d m} {second : OrderedGadget F d n}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second) :
    paletteLabelRawJuxtaposeProgram.run
        (paletteLabelRawWords firstCert.labelledCode,
          paletteLabelRawWords secondCert.labelledCode) =
      paletteLabelRawWords
        (firstCert.juxtapose secondCert).labelledCode := by
  rw [paletteLabelRawJuxtaposeProgram_run]
  apply Prod.ext
  · change (RawShapeCode.ofShapeCode first.shape).disjointUnion
        (RawShapeCode.ofShapeCode second.shape) =
      RawShapeCode.ofShapeCode (first.juxtapose second).shape
    exact (RawShapeCode.ofShapeCode_disjointUnion
      first.shape second.shape).symm
  · change
      LabelledCode.encodedWords closedVertexLabelEncoding
          firstCert.labelledCode ++
        LabelledCode.encodedWords closedVertexLabelEncoding
          secondCert.labelledCode =
        LabelledCode.encodedWords closedVertexLabelEncoding
          (firstCert.juxtapose secondCert).labelledCode
    rw [PaletteFlagGadget.juxtapose_labelledCode]
    simp [LabelledCode.encodedWords,
      LabelledCode.disjointUnionDependent,
      closedVertexLabelEncoding]
    have hfun :
        (fun vertex =>
          (prodBitEncoding boolBitEncoding natBitEncoding).encode
            (Fin.addCases firstCert.labelledCode.signatureCode
              secondCert.labelledCode.signatureCode vertex)) =
        Fin.addCases
          (fun vertex =>
            (prodBitEncoding boolBitEncoding natBitEncoding).encode
              (firstCert.labelledCode.signatureCode vertex))
          (fun vertex =>
            (prodBitEncoding boolBitEncoding natBitEncoding).encode
              (secondCert.labelledCode.signatureCode vertex)) := by
      funext vertex
      refine Fin.addCases (fun _ => by simp) (fun _ => by simp) vertex
    rw [hfun]
    simpa [Fin.append] using
      (List.ofFn_fin_append
        (fun vertex =>
          (prodBitEncoding boolBitEncoding natBitEncoding).encode
            (firstCert.labelledCode.signatureCode vertex))
        (fun vertex =>
          (prodBitEncoding boolBitEncoding natBitEncoding).encode
            (secondCert.labelledCode.signatureCode vertex))).symm

end SymPlGH.Bridge
