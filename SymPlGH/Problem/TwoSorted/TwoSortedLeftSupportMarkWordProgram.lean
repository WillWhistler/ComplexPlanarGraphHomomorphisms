module

public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Source-paid insertion of a fixed left support mark word

The public input parser yields a canonical numeric record. A framed
row machine appends the fixed palette labels once at each left vertex,
and the public writer serializes the resulting certified record.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev TwoSortedLeftSupportMarkWordProgram.GraphBits :=
  bitizedEncoding encodePlaneInput encodePlaneInput_injective
open TwoSortedLeftSupportMarkWordProgram
abbrev TwoSortedLeftSupportMarkWordProgram.NatBits := natBitEncoding
abbrev TwoSortedLeftSupportMarkWordProgram.RowBits := listBitEncoding NatBits
abbrev TwoSortedLeftSupportMarkWordProgram.RowsBits := listBitEncoding RowBits
abbrev TwoSortedLeftSupportMarkWordProgram.MarkPairBits := prodBitEncoding RowsBits RowsBits

/-- The exact public record after inserting the same actual unary
labels at each left vertex. -/
def appendLeftMarkWordRecord (marks : List ℕ)
    (record : PlaneInput × (MarkRows × MarkRows)) :
    PlaneInput × (MarkRows × MarkRows) :=
  (record.1, (record.2.1.map (fun row => row ++ marks), record.2.2))

/-- Adding a left support mark word appends it to the record. -/
theorem addLeftSupportMarkWord_publicRecord
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (marks : List (Fin P.leftFields.length))
    (input : FieldedInput (restrictedLeftPresentation P T e)) :
    (addLeftSupportMarkWord P T e marks input).publicRecord =
      appendLeftMarkWordRecord (marks.map Fin.val) input.publicRecord := by
  unfold FieldedInput.publicRecord appendLeftMarkWordRecord
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only [addLeftSupportMarkWord, List.map_ofFn,
      List.map_append, List.map_map]
    congr 1
  · rfl

/-- Append a fixed natural label word to a framed natural row. -/
def appendLeftMarkWordRowProgram (labels : List ℕ) :
    Program (List ℕ) (List ℕ) RowBits RowBits :=
  (appendFramedList NatBits).comp
    ((Program.identity RowBits).fanout
      (constant RowBits RowBits labels))

/-- Running `appendLeftMarkWordRowProgram` on `row` returns `row ++ labels`. -/
@[simp] theorem appendLeftMarkWordRowProgram_run
    (labels : List ℕ) (row : List ℕ) :
    (appendLeftMarkWordRowProgram labels).run row = row ++ labels := by
  simp [appendLeftMarkWordRowProgram]

/-- Transform only the left mark rows in the canonical public record.
The graph word and every right mark row are copied. -/
def appendLeftMarkWordRecordProgram (labels : List ℕ) :
    Program (PlaneInput × (MarkRows × MarkRows))
      (PlaneInput × (MarkRows × MarkRows))
      canonicalRecordBits canonicalRecordBits := by
  let graph := projectFirst GraphBits MarkPairBits
  let pair := projectSecond GraphBits MarkPairBits
  let left := (projectFirst RowsBits RowsBits).comp pair
  let right := (projectSecond RowsBits RowsBits).comp pair
  let changed := (mapFramedList (appendLeftMarkWordRowProgram labels)).comp left
  exact graph.fanout (changed.fanout right)

/-- Running `appendLeftMarkWordRecordProgram` on `record` returns `appendLeftMarkWordRecord labels
    record`. -/
@[simp] theorem appendLeftMarkWordRecordProgram_run
    (labels : List ℕ) (record : PlaneInput × (MarkRows × MarkRows)) :
    (appendLeftMarkWordRecordProgram labels).run record =
      appendLeftMarkWordRecord labels record := by
  simp [appendLeftMarkWordRecordProgram, appendLeftMarkWordRecord]

set_option backward.proofsInPublic true in
/-- The canonical writer inserts the supplied actual support marks
into the official two-sorted query word at standard polynomial cost. -/
def addLeftSupportMarkWordInputProgram
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (marks : List (Fin P.leftFields.length)) :
    Program (FieldedInput (restrictedLeftPresentation P T e))
      (FieldedInput P)
      (fieldedInputBits (restrictedLeftPresentation P T e))
      (fieldedInputBits P) := by
  let Q := restrictedLeftPresentation P T e
  let record := (appendLeftMarkWordRecordProgram (marks.map Fin.val)).comp
    (fieldedCanonicalRecordProgram Q)
  let certified :=
    (record.transport
      (fun input : FieldedInput Q =>
        (addLeftSupportMarkWord P T e marks input).publicRecord)
      (by
        intro input
        change (appendLeftMarkWordRecordProgram (marks.map Fin.val)).run
          ((fieldedCanonicalRecordProgram Q).run input) = _
        rw [fieldedCanonicalRecordProgram_run,
          appendLeftMarkWordRecordProgram_run]
        exact (addLeftSupportMarkWord_publicRecord P T e marks input).symm))
      |>.certifyOutput (by
        intro input
        exact (addLeftSupportMarkWord P T e marks input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram P).comp certified

/-- The program adds the left support mark word to a fielded input. -/
@[simp] theorem addLeftSupportMarkWordInputProgram_run
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (marks : List (Fin P.leftFields.length))
    (input : FieldedInput (restrictedLeftPresentation P T e)) :
    (addLeftSupportMarkWordInputProgram P T e marks).run input =
      addLeftSupportMarkWord P T e marks input := by
  apply FieldedInput.publicRecord_injective P
  simp only [addLeftSupportMarkWordInputProgram, Program.comp_run,
    certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

end SymPlGH.TwoSorted
