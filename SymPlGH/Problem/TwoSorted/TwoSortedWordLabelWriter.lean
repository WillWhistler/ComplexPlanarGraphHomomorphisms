module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Replacing every mark word by one computed label

The graph stays in its public encoding. The mark parser supplies
typed lists at each vertex, whose bytes are those of the canonical
natural-label lists. A program for one word is lifted to all vertex rows
and the certified record writer prints one label per vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open scoped Classical

abbrev TwoSortedWordLabelWriter.GraphBits := bitizedEncoding encodePlaneInput encodePlaneInput_injective
open TwoSortedWordLabelWriter
abbrev TwoSortedWordLabelWriter.WordBits (size : ℕ) := listBitEncoding (finBitEncoding size)
abbrev TwoSortedWordLabelWriter.WordRowsBits (size : ℕ) := listBitEncoding (WordBits size)

/-- The framed graph and both literal, typed mark-word rows. -/
def typedWordRecord {l r : ℕ} {Q : Presentation l r} (input : FieldedInput Q) :
    PlaneInput × (List (List (Fin Q.leftFields.length)) × List (List (Fin Q.rightFields.length))) :=
  (input.graph, (List.ofFn input.leftMarks, List.ofFn input.rightMarks))

theorem wordRows_encode (n : ℕ) (rows : List (List (Fin n))) :
    (listBitEncoding (listBitEncoding natBitEncoding)).encode
      (rows.map (List.map Fin.val)) = (WordRowsBits n).encode rows := by
  apply listBitEncoding_encode_map_of_encode_eq (WordBits n) (listBitEncoding natBitEncoding)
  intro word
  exact listBitEncoding_encode_map_of_encode_eq (finBitEncoding n) natBitEncoding
    Fin.val (fun _ => rfl) word

/-- Parse the public fielded record without changing its mark codes. -/
def typedWordRecordProgram {l r : ℕ} (Q : Presentation l r) :
    Program (FieldedInput Q)
      (PlaneInput × (List (List (Fin Q.leftFields.length)) × List (List (Fin Q.rightFields.length))))
      (fieldedInputBits Q) (prodBitEncoding GraphBits
        (prodBitEncoding (WordRowsBits Q.leftFields.length) (WordRowsBits Q.rightFields.length))) :=
  Program.ofPolytime _ _ typedWordRecord (by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id) (raw := (fieldedCanonicalRecordProgram Q).polytime)
    · intro _; rfl
    · intro input
      rw [fieldedCanonicalRecordProgram_run]
      change canonicalRecordBits.encode input.publicRecord = _
      have record : input.publicRecord =
          (input.graph, ((List.ofFn input.leftMarks).map (List.map Fin.val),
            (List.ofFn input.rightMarks).map (List.map Fin.val))) := by
        simp [FieldedInput.publicRecord, List.map_ofFn, Function.comp_def]
      rw [record]
      simp only [canonicalRecordBits, typedWordRecord, prodBitEncoding_encode, wordRows_encode])

/-- The program writes the typed word record of a fielded input. -/
@[simp] theorem typedWordRecordProgram_run {l r : ℕ} (Q : Presentation l r)
    (input : FieldedInput Q) : (typedWordRecordProgram Q).run input = typedWordRecord input := rfl

def printRowsProgram {source target : ℕ}
    (program : Program (List (Fin source)) (Fin target) (WordBits source) (finBitEncoding target)) :
    Program (List (List (Fin source))) MarkRows (WordRowsBits source)
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  mapFramedList ((singletonFramedList natBitEncoding).comp
    ((ofFiniteDomain (finBitEncoding target) natBitEncoding Fin.val).comp program))

@[simp] theorem printRowsProgram_run {source target : ℕ}
    (program : Program (List (Fin source)) (Fin target) (WordBits source) (finBitEncoding target))
    (words : List (List (Fin source))) :
    (printRowsProgram program).run words = words.map (fun row => [(program.run row).val]) := by
  simp [printRowsProgram, Program.comp_run, ofFiniteDomain_run]

/-- The same graph with each mark word replaced by the supplied label. -/
def wordMappedFieldedInput {l r : ℕ} (Q P : Presentation l r)
    (left : List (Fin Q.leftFields.length) → Fin P.leftFields.length)
    (right : List (Fin Q.rightFields.length) → Fin P.rightFields.length)
    (input : FieldedInput Q) : FieldedInput P where
  graph := input.graph
  leftMarks v := [left (input.leftMarks v)]
  rightMarks v := [right (input.rightMarks v)]

/-- Lift two source-paid word programs to a single graph-preserving
fielded input transformation. -/
def wordMappedFieldedInputProgram {l r : ℕ} (Q P : Presentation l r)
    (left : Program (List (Fin Q.leftFields.length)) (Fin P.leftFields.length)
      (WordBits Q.leftFields.length) (finBitEncoding P.leftFields.length))
    (right : Program (List (Fin Q.rightFields.length)) (Fin P.rightFields.length)
      (WordBits Q.rightFields.length) (finBitEncoding P.rightFields.length)) :
    Program (FieldedInput Q) (FieldedInput P) (fieldedInputBits Q) (fieldedInputBits P) := by
  let record := (((printRowsProgram left).parallel (printRowsProgram right)).mapSecond
    GraphBits).comp (typedWordRecordProgram Q)
  let source (input : FieldedInput Q) := wordMappedFieldedInput Q P left.run right.run input
  have exactRecord (input : FieldedInput Q) : record.run input = (source input).publicRecord := by
    simp only [record, Program.comp_run, Program.mapSecond_run, typedWordRecordProgram_run,
      typedWordRecord, Program.parallel_run, printRowsProgram_run, List.map_ofFn]
    rfl
  let certified := record.certifyOutput (predicate := FieldedRecordValid P)
    (fun input => exactRecord input ▸ (source input).publicRecord_valid)
  exact ((certifiedRecordToFieldedProgram P).comp certified).transport source (fun input => by
    apply FieldedInput.publicRecord_injective P
    change (CertifiedFieldedRecord.toFieldedInput (certified.run input)).publicRecord = _
    rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
    exact exactRecord input)

/-- The program relabels each mark word of a fielded input by the left and right word programs. -/
@[simp] theorem wordMappedFieldedInputProgram_run {l r : ℕ} (Q P : Presentation l r)
    (left : Program (List (Fin Q.leftFields.length)) (Fin P.leftFields.length)
      (WordBits Q.leftFields.length) (finBitEncoding P.leftFields.length))
    (right : Program (List (Fin Q.rightFields.length)) (Fin P.rightFields.length)
      (WordBits Q.rightFields.length) (finBitEncoding P.rightFields.length))
    (input : FieldedInput Q) :
    (wordMappedFieldedInputProgram Q P left right).run input =
      wordMappedFieldedInput Q P left.run right.run input := rfl

end SymPlGH.TwoSorted
