module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Typed certificates for the fielded two-sorted record

The public word fixes the number of vertex rows and every natural mark
label. Its `FieldedInput` type supplies proofs that the row counts and
palette labels are in range. These proofs can be carried by the
canonical numeric record without adding bits to its code.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

noncomputable section

/-- A fielded record is valid when its mark rows match the vertex counts and all labels are in
    range. -/
def FieldedRecordValid
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (record : PlaneInput × (MarkRows × MarkRows)) : Prop :=
  record.2.1.length = record.1.val.leftVertices ∧
  record.2.2.length = record.1.val.rightVertices ∧
  (∀ row ∈ record.2.1,
    ∀ label ∈ row, label < P.leftFields.length) ∧
  (∀ row ∈ record.2.2,
    ∀ label ∈ row, label < P.rightFields.length)

/-- The public record of a fielded input is valid. -/
theorem FieldedInput.publicRecord_valid
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    FieldedRecordValid P input.publicRecord := by
  refine ⟨by simp [FieldedInput.publicRecord],
    by simp [FieldedInput.publicRecord], ?_, ?_⟩
  · intro row hrow label hlabel
    change row ∈ List.ofFn
      (fun v : Fin input.graph.val.leftVertices =>
        (input.leftMarks v).map Fin.val) at hrow
    obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨mark, _, rfl⟩ := List.mem_map.mp hlabel
    exact mark.isLt
  · intro row hrow label hlabel
    change row ∈ List.ofFn
      (fun v : Fin input.graph.val.rightVertices =>
        (input.rightMarks v).map Fin.val) at hrow
    obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨mark, _, rfl⟩ := List.mem_map.mp hlabel
    exact mark.isLt

/-- The valid fielded records. -/
abbrev CertifiedFieldedRecord
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  {record : PlaneInput × (MarkRows × MarkRows) //
    FieldedRecordValid P record}

/-- The certified record of a fielded input. -/
def FieldedInput.certifiedRecord
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) : CertifiedFieldedRecord P :=
  ⟨input.publicRecord, input.publicRecord_valid⟩

def boundedMarkRow (bound : ℕ)
    (row : List ℕ)
    (hrow : ∀ label ∈ row, label < bound) :
    List (Fin bound) :=
  row.attach.map (fun label =>
    ⟨label.val, hrow label.val label.property⟩)

private theorem boundedMarkRow_map_val (bound : ℕ)
    (row : List ℕ)
    (hrow : ∀ label ∈ row, label < bound) :
    (boundedMarkRow bound row hrow).map Fin.val = row := by
  simpa [boundedMarkRow, List.map_map] using
    (List.attach_map_val (l := row) (f := id))

/-- Reconstruct the typed palette indices from a certified public
numeric record. No arbitrary default label is needed, including when a
palette has no fields. -/
def CertifiedFieldedRecord.toFieldedInput
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (record : CertifiedFieldedRecord P) : FieldedInput P where
  graph := record.val.1
  leftMarks := fun vertex =>
    let index : Fin record.val.2.1.length :=
      ⟨vertex.val, by
        rw [record.property.1]
        exact vertex.isLt⟩
    let row := record.val.2.1.get index
    boundedMarkRow P.leftFields.length row
      (fun label hlabel =>
        record.property.2.2.1 row
          (List.get_mem record.val.2.1 index)
          label hlabel)
  rightMarks := fun vertex =>
    let index : Fin record.val.2.2.length :=
      ⟨vertex.val, by
        rw [record.property.2.1]
        exact vertex.isLt⟩
    let row := record.val.2.2.get index
    boundedMarkRow P.rightFields.length row
      (fun label hlabel =>
        record.property.2.2.2 row
          (List.get_mem record.val.2.2 index)
          label hlabel)

/-- Converting a certified record to a fielded input and back gives the record. -/
@[simp] theorem CertifiedFieldedRecord.toFieldedInput_publicRecord
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (record : CertifiedFieldedRecord P) :
    record.toFieldedInput.publicRecord = record.val := by
  rcases record with ⟨⟨graph, leftRows, rightRows⟩,
    ⟨hlenLeft, hlenRight, hleft, hright⟩⟩
  simp only [CertifiedFieldedRecord.toFieldedInput,
    FieldedInput.publicRecord, boundedMarkRow_map_val]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change leftRows.length = graph.val.leftVertices at hlenLeft
    apply List.ext_getElem
    · simpa using hlenLeft.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  · change rightRows.length = graph.val.rightVertices at hlenRight
    apply List.ext_getElem
    · simpa using hlenRight.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl

/-- The public record map is injective. -/
theorem FieldedInput.publicRecord_injective
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Function.Injective
      (FieldedInput.publicRecord : FieldedInput P →
        PlaneInput × (MarkRows × MarkRows)) := by
  intro first second hrecord
  apply encodeFieldedInput_injective P
  rw [encodeFieldedInput_eq_publicRecord P first,
    encodeFieldedInput_eq_publicRecord P second,
    hrecord]

/-- Converting a fielded input to its certified record and back gives the input. -/
@[simp] theorem FieldedInput.certifiedRecord_toFieldedInput
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.certifiedRecord.toFieldedInput = input := by
  apply FieldedInput.publicRecord_injective P
  exact input.certifiedRecord.toFieldedInput_publicRecord

/-- The record of the input of a certified record is the record. -/
@[simp] theorem CertifiedFieldedRecord.toFieldedInput_certifiedRecord
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (record : CertifiedFieldedRecord P) :
    record.toFieldedInput.certifiedRecord = record := by
  apply Subtype.ext
  exact record.toFieldedInput_publicRecord

/-- The bit encoding of `PlaneInput × (MarkRows × MarkRows)`. -/
def canonicalRecordBits :
    BitEncoding (PlaneInput × (MarkRows × MarkRows)) :=
  prodBitEncoding
    (bitizedEncoding encodePlaneInput encodePlaneInput_injective)
    (prodBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding))
      (listBitEncoding (listBitEncoding natBitEncoding)))

/-- The physical parser attaches row-count and palette-index proofs to
the canonical nested numeric record with no change in the output word. -/
def fieldedCertifiedRecordProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (FieldedInput P) (CertifiedFieldedRecord P)
      (fieldedInputBits P)
      (BitEncoding.restrict canonicalRecordBits
        (FieldedRecordValid P)) := by
  exact (fieldedCanonicalRecordProgram P).certifyOutput
    (by
      intro input
      rw [fieldedCanonicalRecordProgram_run]
      exact input.publicRecord_valid)

/-- Running `fieldedCertifiedRecordProgram` on `input` returns `input.certifiedRecord`. -/
@[simp] theorem fieldedCertifiedRecordProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    (fieldedCertifiedRecordProgram P).run input =
      input.certifiedRecord := by
  apply Subtype.ext
  exact fieldedCanonicalRecordProgram_run P input

end
end SymPlGH.TwoSorted
