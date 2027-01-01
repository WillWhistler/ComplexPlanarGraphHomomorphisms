module

public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkValue
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Source-paid insertion of an actual left support mark

The public input parser yields a canonical numeric record. A framed
row machine appends the fixed palette label once at each left vertex,
and the public writer serializes the resulting certified record.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev TwoSortedLeftSupportMarkProgram.GraphBits :=
  bitizedEncoding encodePlaneInput encodePlaneInput_injective
open TwoSortedLeftSupportMarkProgram
abbrev TwoSortedLeftSupportMarkProgram.NatBits := natBitEncoding
abbrev TwoSortedLeftSupportMarkProgram.RowBits := listBitEncoding NatBits
abbrev TwoSortedLeftSupportMarkProgram.RowsBits := listBitEncoding RowBits
abbrev TwoSortedLeftSupportMarkProgram.MarkPairBits := prodBitEncoding RowsBits RowsBits

/-- The exact public record after inserting the same actual unary
label at each left vertex. -/
def appendLeftMarkRecord (mark : ℕ)
    (record : PlaneInput × (MarkRows × MarkRows)) :
    PlaneInput × (MarkRows × MarkRows) :=
  (record.1, (record.2.1.map (fun row => row ++ [mark]), record.2.2))

/-- Adding a left support mark appends it to the record. -/
theorem addLeftSupportMark_publicRecord
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (mark : Fin P.leftFields.length)
    (input : FieldedInput (restrictedLeftPresentation P T e)) :
    (addLeftSupportMark P T e mark input).publicRecord =
      appendLeftMarkRecord mark.val input.publicRecord := by
  unfold FieldedInput.publicRecord appendLeftMarkRecord
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only [addLeftSupportMark, List.map_ofFn,
      List.map_append, List.map_map]
    congr 1
  · rfl

/-- Append one fixed natural label to a framed natural row. -/
def appendLeftMarkRowProgram (label : ℕ) :
    Program (List ℕ) (List ℕ) RowBits RowBits :=
  (appendSingletonFramedList NatBits).comp
    ((Program.identity RowBits).fanout
      (constant RowBits NatBits label))

/-- Running `appendLeftMarkRowProgram` on `row` returns `row ++ [label]`. -/
@[simp] theorem appendLeftMarkRowProgram_run
    (label : ℕ) (row : List ℕ) :
    (appendLeftMarkRowProgram label).run row = row ++ [label] := by
  simp [appendLeftMarkRowProgram]

/-- Transform only the left mark rows in the canonical public record.
The graph word and every right mark row are copied. -/
def appendLeftMarkRecordProgram (label : ℕ) :
    Program (PlaneInput × (MarkRows × MarkRows))
      (PlaneInput × (MarkRows × MarkRows))
      canonicalRecordBits canonicalRecordBits := by
  let graph := projectFirst GraphBits MarkPairBits
  let pair := projectSecond GraphBits MarkPairBits
  let left := (projectFirst RowsBits RowsBits).comp pair
  let right := (projectSecond RowsBits RowsBits).comp pair
  let changed := (mapFramedList (appendLeftMarkRowProgram label)).comp left
  exact graph.fanout (changed.fanout right)

/-- Running `appendLeftMarkRecordProgram` on `record` returns `appendLeftMarkRecord label record`. -/
@[simp] theorem appendLeftMarkRecordProgram_run
    (label : ℕ) (record : PlaneInput × (MarkRows × MarkRows)) :
    (appendLeftMarkRecordProgram label).run record =
      appendLeftMarkRecord label record := by
  simp [appendLeftMarkRecordProgram, appendLeftMarkRecord]

set_option backward.proofsInPublic true in
/-- The canonical writer inserts the supplied actual support mark
into the official two-sorted query word at standard polynomial cost. -/
def addLeftSupportMarkInputProgram
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (mark : Fin P.leftFields.length) :
    Program (FieldedInput (restrictedLeftPresentation P T e))
      (FieldedInput P)
      (fieldedInputBits (restrictedLeftPresentation P T e))
      (fieldedInputBits P) := by
  let Q := restrictedLeftPresentation P T e
  let record := (appendLeftMarkRecordProgram mark.val).comp
    (fieldedCanonicalRecordProgram Q)
  let certified :=
    (record.transport
      (fun input : FieldedInput Q =>
        (addLeftSupportMark P T e mark input).publicRecord)
      (by
        intro input
        change (appendLeftMarkRecordProgram mark.val).run
          ((fieldedCanonicalRecordProgram Q).run input) = _
        rw [fieldedCanonicalRecordProgram_run,
          appendLeftMarkRecordProgram_run]
        exact (addLeftSupportMark_publicRecord P T e mark input).symm))
      |>.certifyOutput (by
        intro input
        exact (addLeftSupportMark P T e mark input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram P).comp certified

/-- The program adds the left support mark to a fielded input. -/
@[simp] theorem addLeftSupportMarkInputProgram_run
    {r q l : ℕ} (P : Presentation r q)
    (T : Fin r → Prop) (e : Fin l ≃ {x : Fin r // T x})
    (mark : Fin P.leftFields.length)
    (input : FieldedInput (restrictedLeftPresentation P T e)) :
    (addLeftSupportMarkInputProgram P T e mark).run input =
      addLeftSupportMark P T e mark input := by
  apply FieldedInput.publicRecord_injective P
  simp only [addLeftSupportMarkInputProgram, Program.comp_run,
    certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

end SymPlGH.TwoSorted
