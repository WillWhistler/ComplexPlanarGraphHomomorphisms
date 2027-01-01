module

public import SymPlGH.Problem.TwoSorted.TwoSortedVirtualLeftFieldValue
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed substitution of a virtual left unary field

The virtual palette has one extra field at the last numeric index.
Each such label is replaced by a fixed actual mark word. All original
labels and the graph word are retained. The construction parses and
prints the public source word with polynomial-time framed-list machines.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev TwoSortedVirtualLeftFieldProgram.GraphBits :=
  bitizedEncoding encodePlaneInput encodePlaneInput_injective
open TwoSortedVirtualLeftFieldProgram
abbrev TwoSortedVirtualLeftFieldProgram.NatBits := natBitEncoding
abbrev TwoSortedVirtualLeftFieldProgram.RowBits := listBitEncoding NatBits
abbrev TwoSortedVirtualLeftFieldProgram.RowsBits := listBitEncoding RowBits
abbrev TwoSortedVirtualLeftFieldProgram.MarkPairBits := prodBitEncoding RowsBits RowsBits

/-- Numeric version of the fixed virtual-label substitution. -/
def expandVirtualLeftNumber (oldCount : ℕ) (marks : List ℕ)
    (label : ℕ) : List ℕ :=
  if label = oldCount then marks else [label]

/-- On a well-typed virtual-palette index, the numeric and typed
expansions have the same public labels. -/
theorem expandVirtualLeftLabel_map_val {r q : ℕ}
    (P : Presentation r q) (marks : List (Fin P.leftFields.length))
    (label : Fin (appendVirtualLeftField P marks).leftFields.length) :
    (expandVirtualLeftLabel P marks label).map Fin.val =
      expandVirtualLeftNumber P.leftFields.length (marks.map Fin.val) label.val := by
  have hb : label.val < P.leftFields.length + 1 := by
    simpa [appendVirtualLeftField] using label.isLt
  by_cases h : label.val < P.leftFields.length
  · have hne : label.val ≠ P.leftFields.length := by omega
    simp [expandVirtualLeftLabel, expandVirtualLeftNumber, h, hne]
  · have heq : label.val = P.leftFields.length := by omega
    simp [expandVirtualLeftLabel, expandVirtualLeftNumber, heq]

/-- Exact public record after replacing each virtual field occurrence. -/
def substituteVirtualLeftRecord (oldCount : ℕ) (marks : List ℕ)
    (record : PlaneInput × (MarkRows × MarkRows)) :
    PlaneInput × (MarkRows × MarkRows) :=
  (record.1,
    (record.2.1.map (fun row =>
      row.flatMap (expandVirtualLeftNumber oldCount marks)), record.2.2))

/-- Substituting the virtual field rewrites the record. -/
theorem substituteVirtualLeftField_publicRecord {r q : ℕ}
    (P : Presentation r q) (marks : List (Fin P.leftFields.length))
    (input : FieldedInput (appendVirtualLeftField P marks)) :
    (substituteVirtualLeftField P marks input).publicRecord =
      substituteVirtualLeftRecord P.leftFields.length
        (marks.map Fin.val) input.publicRecord := by
  unfold FieldedInput.publicRecord substituteVirtualLeftRecord
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only [substituteVirtualLeftField, List.map_ofFn]
    congr 1
    funext vertex
    simp only [List.map_flatMap, Function.comp_apply, List.flatMap_map]
    apply List.flatMap_congr
    intro label _
    exact expandVirtualLeftLabel_map_val P marks label
  · rfl

/-- One numeric mark expands to its original singleton or to the fixed
actual word if it names the extra field. -/
def expandVirtualLeftNumberProgram (oldCount : ℕ) (marks : List ℕ) :
    Program ℕ (List ℕ) NatBits RowBits := by
  let test := equal.comp
    ((Program.identity NatBits).fanout (constant NatBits NatBits oldCount))
  let alternatives :=
    (constant NatBits RowBits marks).fanout
      (singletonFramedList NatBits)
  exact (selectByBool RowBits).comp (test.fanout alternatives)

/-- Running `expandVirtualLeftNumberProgram` on `label` returns `expandVirtualLeftNumber oldCount
    marks label`. -/
@[simp] theorem expandVirtualLeftNumberProgram_run
    (oldCount : ℕ) (marks : List ℕ) (label : ℕ) :
    (expandVirtualLeftNumberProgram oldCount marks).run label =
      expandVirtualLeftNumber oldCount marks label := by
  simp [expandVirtualLeftNumberProgram, expandVirtualLeftNumber]

/-- A row substitutes all virtual labels in source order. -/
def substituteVirtualLeftRowProgram (oldCount : ℕ) (marks : List ℕ) :
    Program (List ℕ) (List ℕ) RowBits RowBits :=
  (flattenFramedList NatBits).comp
    (mapFramedList (expandVirtualLeftNumberProgram oldCount marks))

/-- Running `substituteVirtualLeftRowProgram` on `row` returns `row.flatMap
    (expandVirtualLeftNumber oldCount marks)`. -/
@[simp] theorem substituteVirtualLeftRowProgram_run
    (oldCount : ℕ) (marks row : List ℕ) :
    (substituteVirtualLeftRowProgram oldCount marks).run row =
      row.flatMap (expandVirtualLeftNumber oldCount marks) := by
  simp only [substituteVirtualLeftRowProgram, Program.comp_run,
    mapFramedList_run, flattenFramedList_run, List.flatMap]
  congr 1
  apply List.map_congr_left
  intro label _
  exact expandVirtualLeftNumberProgram_run oldCount marks label

/-- The graph and right rows are copied; every left row is rewritten. -/
def substituteVirtualLeftRecordProgram (oldCount : ℕ) (marks : List ℕ) :
    Program (PlaneInput × (MarkRows × MarkRows))
      (PlaneInput × (MarkRows × MarkRows))
      canonicalRecordBits canonicalRecordBits := by
  let graph := projectFirst GraphBits MarkPairBits
  let pair := projectSecond GraphBits MarkPairBits
  let left := (projectFirst RowsBits RowsBits).comp pair
  let right := (projectSecond RowsBits RowsBits).comp pair
  let changed := (mapFramedList
    (substituteVirtualLeftRowProgram oldCount marks)).comp left
  exact graph.fanout (changed.fanout right)

/-- Running `substituteVirtualLeftRecordProgram` on `record` returns `substituteVirtualLeftRecord
    oldCount marks record`. -/
@[simp] theorem substituteVirtualLeftRecordProgram_run
    (oldCount : ℕ) (marks : List ℕ)
    (record : PlaneInput × (MarkRows × MarkRows)) :
    (substituteVirtualLeftRecordProgram oldCount marks).run record =
      substituteVirtualLeftRecord oldCount marks record := by
  simp [substituteVirtualLeftRecordProgram, substituteVirtualLeftRecord]

set_option backward.proofsInPublic true in
/-- Source-paid writer from the virtual fielded language back to the
actual palette. It emits the exact official encoding. -/
def substituteVirtualLeftFieldInputProgram {r q : ℕ}
    (P : Presentation r q) (marks : List (Fin P.leftFields.length)) :
    Program (FieldedInput (appendVirtualLeftField P marks))
      (FieldedInput P)
      (fieldedInputBits (appendVirtualLeftField P marks))
      (fieldedInputBits P) := by
  let Q := appendVirtualLeftField P marks
  let record :=
    (substituteVirtualLeftRecordProgram P.leftFields.length
      (marks.map Fin.val)).comp (fieldedCanonicalRecordProgram Q)
  let certified :=
    (record.transport
      (fun input : FieldedInput Q =>
        (substituteVirtualLeftField P marks input).publicRecord)
      (by
        intro input
        change (substituteVirtualLeftRecordProgram P.leftFields.length
          (marks.map Fin.val)).run
          ((fieldedCanonicalRecordProgram Q).run input) = _
        rw [fieldedCanonicalRecordProgram_run,
          substituteVirtualLeftRecordProgram_run]
        exact (substituteVirtualLeftField_publicRecord P marks input).symm))
      |>.certifyOutput (by
        intro input
        exact (substituteVirtualLeftField P marks input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram P).comp certified

/-- The program substitutes the virtual left field in a fielded input. -/
@[simp] theorem substituteVirtualLeftFieldInputProgram_run {r q : ℕ}
    (P : Presentation r q) (marks : List (Fin P.leftFields.length))
    (input : FieldedInput (appendVirtualLeftField P marks)) :
    (substituteVirtualLeftFieldInputProgram P marks).run input =
      substituteVirtualLeftField P marks input := by
  apply FieldedInput.publicRecord_injective P
  simp only [substituteVirtualLeftFieldInputProgram, Program.comp_run,
    certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

end SymPlGH.TwoSorted
