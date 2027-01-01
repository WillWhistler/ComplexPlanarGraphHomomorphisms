module

public import SymPlGH.Problem.TwoSorted.TwoSortedRootedMacroWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.OfPolytime
public import Mathlib.Tactic

/-!
# Literal singleton labels for the rooted macro printer

The one-table source promise certifies that each public mark row is a
singleton. The label passed to the rooted macro printer is read at
position zero of that actual row. No value is selected from the proof.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators
open SymPlGH
open SymPlGH.Complexity.Structured

/-- The singleton's literal label, with nonemptiness supplied by the
source promise. -/
def SingleResidueInput.literalLeftLabel
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R)
    (v : Fin input.val.graph.val.leftVertices) :
    Fin P.leftFields.length :=
  (input.val.leftMarks v).get ⟨0, by
    obtain ⟨mark, hmarks, _⟩ := input.property.1 v
    simp [hmarks]⟩

/-- The single mark of a right vertex of a single residue input. -/
def SingleResidueInput.literalRightLabel
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R)
    (v : Fin input.val.graph.val.rightVertices) :
    Fin P.rightFields.length :=
  (input.val.rightMarks v).get ⟨0, by
    obtain ⟨mark, hmarks, _⟩ := input.property.2 v
    simp [hmarks]⟩

/-- The left marks of a single-residue input are a single literal mark. -/
theorem SingleResidueInput.leftMarks_eq_literalSingleton
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R)
    (v : Fin input.val.graph.val.leftVertices) :
    input.val.leftMarks v = [input.literalLeftLabel v] := by
  obtain ⟨mark, hmarks, _⟩ := input.property.1 v
  simp [SingleResidueInput.literalLeftLabel, hmarks]

/-- The right marks of a single-residue input are a single literal mark. -/
theorem SingleResidueInput.rightMarks_eq_literalSingleton
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R)
    (v : Fin input.val.graph.val.rightVertices) :
    input.val.rightMarks v = [input.literalRightLabel v] := by
  obtain ⟨mark, hmarks, _⟩ := input.property.2 v
  simp [SingleResidueInput.literalRightLabel, hmarks]

private theorem flatten_singleton_ofFn {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.ofFn_succ, List.flatten_cons, List.singleton_append, ih]

/-- Every old vertex gets its literal source label in source order. -/
def SingleResidueInput.literalMacroLabels
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R) :
    List (Fin P.leftFields.length) × List (Fin P.rightFields.length) :=
  (List.ofFn input.literalLeftLabel,
    List.ofFn input.literalRightLabel)

/-- There is one macro label per vertex. -/
theorem SingleResidueInput.literalMacroLabels_lengths
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R) :
    input.literalMacroLabels.1.length = input.val.graph.val.leftVertices ∧
    input.literalMacroLabels.2.length = input.val.graph.val.rightVertices := by
  simp [SingleResidueInput.literalMacroLabels]

/-- The flattened left mark rows of the public record are the values of the left macro labels. -/
theorem SingleResidueInput.publicRecord_flatten_left
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R) :
    input.val.publicRecord.2.1.flatten =
      input.literalMacroLabels.1.map Fin.val := by
  simp only [FieldedInput.publicRecord,
    SingleResidueInput.literalMacroLabels, List.map_ofFn]
  conv_lhs =>
    arg 1
    arg 1
    ext v
    rw [input.leftMarks_eq_literalSingleton v]
  exact flatten_singleton_ofFn _

/-- The flattened right mark rows of the public record are the values of the right macro labels. -/
theorem SingleResidueInput.publicRecord_flatten_right
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R) :
    input.val.publicRecord.2.2.flatten =
      input.literalMacroLabels.2.map Fin.val := by
  simp only [FieldedInput.publicRecord,
    SingleResidueInput.literalMacroLabels, List.map_ofFn]
  conv_lhs =>
    arg 1
    arg 1
    ext v
    rw [input.rightMarks_eq_literalSingleton v]
  exact flatten_singleton_ofFn _

/-- The graph is retained verbatim; its edges, parallel occurrences and
isolated vertices remain in the same numeric positions. -/
def SingleResidueInput.toLabelledMacroPlaneInput
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R) :
    LabelledMacroPlaneInput P.leftFields.length P.rightFields.length :=
  ⟨(input.val.graph, input.literalMacroLabels),
    input.literalMacroLabels_lengths⟩

/-- The labelled macro input has the input graph. -/
@[simp] theorem SingleResidueInput.toLabelledMacroPlaneInput_graph
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R) :
    input.toLabelledMacroPlaneInput.val.1 = input.val.graph := rfl

/-- The labelled macro input records each left vertex's literal label. -/
@[simp] theorem SingleResidueInput.toLabelledMacroPlaneInput_leftLabel
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R)
    (v : Fin input.val.graph.val.leftVertices) :
    input.toLabelledMacroPlaneInput.val.2.1.get
      (Fin.cast input.literalMacroLabels_lengths.1.symm v) =
      input.literalLeftLabel v := by
  simp [SingleResidueInput.toLabelledMacroPlaneInput,
    SingleResidueInput.literalMacroLabels, Fin.cast]

/-- The labelled macro input records each right vertex's literal label. -/
@[simp] theorem SingleResidueInput.toLabelledMacroPlaneInput_rightLabel
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R)
    (v : Fin input.val.graph.val.rightVertices) :
    input.toLabelledMacroPlaneInput.val.2.2.get
      (Fin.cast input.literalMacroLabels_lengths.2.symm v) =
      input.literalRightLabel v := by
  simp [SingleResidueInput.toLabelledMacroPlaneInput,
    SingleResidueInput.literalMacroLabels, Fin.cast]

/-- Parse the official fielded record, then flatten both literal
singleton mark-row lists. This program also applies to arbitrary
fielded records, for which the output lists need not be vertex labels. -/
noncomputable def literalMacroRawLabelProgram
    {l r : ℕ} (P : Presentation l r) :
    Program (FieldedInput P)
      (PlaneInput × (List ℕ × List ℕ))
      (fieldedInputBits P)
      (prodBitEncoding publicInputBits
        (prodBitEncoding (listBitEncoding natBitEncoding)
          (listBitEncoding natBitEncoding))) :=
  (((flattenFramedList natBitEncoding).parallel
    (flattenFramedList natBitEncoding)).mapSecond publicInputBits).comp
      (fieldedCanonicalRecordProgram P)

/-- Running `literalMacroRawLabelProgram` on `input` returns `(input.graph,
    (input.publicRecord.2.1.flatten, input.publicRecord.2.2.flatten))`. -/
@[simp] theorem literalMacroRawLabelProgram_run
    {l r : ℕ} (P : Presentation l r) (input : FieldedInput P) :
    (literalMacroRawLabelProgram P).run input =
      (input.graph,
        (input.publicRecord.2.1.flatten,
          input.publicRecord.2.2.flatten)) := by
  change (input.publicRecord.1,
    ((flattenFramedList natBitEncoding).parallel
      (flattenFramedList natBitEncoding)).run input.publicRecord.2) = _
  simp [FieldedInput.publicRecord]

/-- The raw label program encodes the labelled macro input. -/
theorem SingleResidueInput.literalMacroRawLabelProgram_encode
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (input : SingleResidueInput R) :
    (prodBitEncoding publicInputBits
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding natBitEncoding))).encode
        ((literalMacroRawLabelProgram P).run input.val) =
      (labelledMacroPlaneInputBits
        P.leftFields.length P.rightFields.length).encode
          input.toLabelledMacroPlaneInput := by
  have hleft :
      (listBitEncoding natBitEncoding).encode
          input.val.publicRecord.2.1.flatten =
        (listBitEncoding
          (finBitEncoding P.leftFields.length)).encode
            input.literalMacroLabels.1 := by
    rw [input.publicRecord_flatten_left]
    exact listBitEncoding_encode_map_of_encode_eq
      (finBitEncoding P.leftFields.length) natBitEncoding
      Fin.val (by intro value; rfl) input.literalMacroLabels.1
  have hright :
      (listBitEncoding natBitEncoding).encode
          input.val.publicRecord.2.2.flatten =
        (listBitEncoding
          (finBitEncoding P.rightFields.length)).encode
            input.literalMacroLabels.2 := by
    rw [input.publicRecord_flatten_right]
    exact listBitEncoding_encode_map_of_encode_eq
      (finBitEncoding P.rightFields.length) natBitEncoding
      Fin.val (by intro value; rfl) input.literalMacroLabels.2
  rw [literalMacroRawLabelProgram_run]
  change (prodBitEncoding publicInputBits
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding natBitEncoding))).encode
        (input.val.graph,
          (input.val.publicRecord.2.1.flatten,
            input.val.publicRecord.2.2.flatten)) =
      (prodBitEncoding publicInputBits
        (prodBitEncoding
          (listBitEncoding (finBitEncoding P.leftFields.length))
          (listBitEncoding (finBitEncoding P.rightFields.length)))).encode
        (input.val.graph, input.literalMacroLabels)
  simp only [prodBitEncoding_encode, hleft, hright]

/-- A standard TM2 program extracts the actual singleton label of each
old vertex. The output uses the macro writer's public encoding; no
certificate bits or palette values selected from proofs are printed. -/
noncomputable def singletonMacroAdapterProgram
    {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) :
    Program (SingleResidueInput R)
      (LabelledMacroPlaneInput
        P.leftFields.length P.rightFields.length)
      (singleResidueBits R)
      (labelledMacroPlaneInputBits
        P.leftFields.length P.rightFields.length) :=
  Program.ofPolytime _ _
    SingleResidueInput.toLabelledMacroPlaneInput
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (fun input : SingleResidueInput R => input.val)
      SingleResidueInput.toLabelledMacroPlaneInput
      (fun _ => rfl)
      (fun input => input.literalMacroRawLabelProgram_encode)
      (literalMacroRawLabelProgram P).polytime)

/-- The adapter program computes the labelled macro plane input. -/
@[simp] theorem singletonMacroAdapterProgram_run
    {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (input : SingleResidueInput R) :
    (singletonMacroAdapterProgram R).run input =
      input.toLabelledMacroPlaneInput := rfl

end SymPlGH.TwoSorted
