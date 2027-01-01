module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedLocalTransport
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# One mark at every vertex

A fielded two-sorted input with at most one mark at every vertex is
rewritten, at the same graph and the same value, as an input with exactly
one mark at every vertex: the palettes receive one constant-one field on
each shore (`padPresentation`), placed at every vertex without a mark
(`padInput`). The writer is a costed program on the public record
(`padInputProgram`). This is the bookkeeping step before the leaf
adjustment of Section 16.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Bridge
open scoped BigOperators Classical

variable {l r : ℕ}

/-- Both palettes extended by one constant-one field. -/
def padPresentation (P : SymPlGH.TwoSorted.Presentation l r) : SymPlGH.TwoSorted.Presentation l r where
  field := P.field
  block := P.block
  leftFields := P.leftFields ++ [fun _ => 1]
  rightFields := P.rightFields ++ [fun _ => 1]

variable (P : SymPlGH.TwoSorted.Presentation l r)

/-- Padding adds one left field. -/
theorem padPresentation_leftLength : (padPresentation P).leftFields.length = P.leftFields.length + 1 := by
  simp [padPresentation]

/-- Padding adds one right field. -/
theorem padPresentation_rightLength : (padPresentation P).rightFields.length = P.rightFields.length + 1 := by
  simp [padPresentation]

/-- An old left label. -/
def padLeft (m : Fin P.leftFields.length) : Fin (padPresentation P).leftFields.length :=
  ⟨m.val, by rw [padPresentation_leftLength]; omega⟩

/-- An old right label. -/
def padRight (m : Fin P.rightFields.length) : Fin (padPresentation P).rightFields.length :=
  ⟨m.val, by rw [padPresentation_rightLength]; omega⟩

/-- The added left label. -/
def unitLeft : Fin (padPresentation P).leftFields.length :=
  ⟨P.leftFields.length, by rw [padPresentation_leftLength]; omega⟩

/-- The added right label. -/
def unitRight : Fin (padPresentation P).rightFields.length :=
  ⟨P.rightFields.length, by rw [padPresentation_rightLength]; omega⟩

/-- Place the unit field at every vertex without a mark. -/
def padInput (input : FieldedInput P) : FieldedInput (padPresentation P) where
  graph := input.graph
  leftMarks v := if input.leftMarks v = [] then [unitLeft P] else (input.leftMarks v).map (padLeft P)
  rightMarks v := if input.rightMarks v = [] then [unitRight P] else (input.rightMarks v).map (padRight P)

/-- At most one left mark at every left vertex. -/
def SingleMark {l r : ℕ} (Q : SymPlGH.TwoSorted.Presentation l r) (y : FieldedInput Q) : Prop :=
  ∀ v, (y.leftMarks v).length ≤ 1

/-- Fielded inputs with at most one left mark at every vertex. -/
abbrev SingleMarkInput {l r : ℕ} (Q : SymPlGH.TwoSorted.Presentation l r) :=
  {y : FieldedInput Q // SingleMark Q y}

/-- Their encoding: the fielded encoding restricted to the predicate. -/
abbrev singleMarkBits {l r : ℕ} (Q : SymPlGH.TwoSorted.Presentation l r) :=
  (fieldedInputBits Q).restrict (SingleMark Q)

/-- At most one mark at every vertex on both shores. -/
def AtMostOneMark (input : FieldedInput P) : Prop :=
  (∀ v, (input.leftMarks v).length ≤ 1) ∧ ∀ v, (input.rightMarks v).length ≤ 1

/-- Padding an input with at most one mark per vertex satisfies the single law. -/
theorem padInput_singleLaw (input : FieldedInput P) (h : AtMostOneMark P input) :
    (freeResiduePalette (padPresentation P)).SingleLaw (padInput P input) := by
  constructor
  · intro v
    simp only [padInput]
    split_ifs with he
    · exact ⟨_, rfl, (Nat.mod_one _).symm⟩
    · obtain ⟨m, hm⟩ : ∃ m, input.leftMarks v = [m] := by
        have := h.1 v
        rcases hl : input.leftMarks v with _ | ⟨m, _ | ⟨m', t⟩⟩
        · exact absurd hl he
        · exact ⟨m, rfl⟩
        · rw [hl] at this; simp at this
      exact ⟨padLeft P m, by rw [hm]; rfl, (Nat.mod_one _).symm⟩
  · intro v
    simp only [padInput]
    split_ifs with he
    · exact ⟨_, rfl, (Nat.mod_one _).symm⟩
    · obtain ⟨m, hm⟩ : ∃ m, input.rightMarks v = [m] := by
        have := h.2 v
        rcases hl : input.rightMarks v with _ | ⟨m, _ | ⟨m', t⟩⟩
        · exact absurd hl he
        · exact ⟨m, rfl⟩
        · rw [hl] at this; simp at this
      exact ⟨padRight P m, by rw [hm]; rfl, (Nat.mod_one _).symm⟩

/-- The numeric row writer: an empty row becomes `[label]`. -/
def padRow (label : ℕ) (row : List ℕ) : List ℕ := if row = [] then [label] else row

abbrev NatBits_evenPad := natBitEncoding
abbrev RowBits_evenPad := listBitEncoding NatBits_evenPad
abbrev RowsBits_evenPad := listBitEncoding RowBits_evenPad
abbrev MarkPairBits_evenPad := prodBitEncoding RowsBits_evenPad RowsBits_evenPad
abbrev GraphBits_evenPad := bitizedEncoding encodePlaneInput encodePlaneInput_injective

/-- A costed program for `padRow`. -/
def padRowProgram (label : ℕ) : Program (List ℕ) (List ℕ) RowBits_evenPad RowBits_evenPad := by
  let empty : Program (List ℕ) Bool RowBits_evenPad boolBitEncoding :=
    equal.comp ((lengthFramedList NatBits_evenPad).fanout (constant RowBits_evenPad NatBits_evenPad 0))
  let raw := (selectByBool RowBits_evenPad).comp
    (empty.fanout ((constant RowBits_evenPad RowBits_evenPad [label]).fanout (Program.identity RowBits_evenPad)))
  exact raw.transport (padRow label) (fun row => by
    by_cases h : row = []
    · subst h; simp [raw, empty, padRow]
    · have hl : row.length ≠ 0 := fun h0 => h (List.length_eq_zero_iff.mp h0)
      simp [raw, empty, padRow, h, hl])

/-- The pad row program pads a row of marks. -/
@[simp] theorem padRowProgram_run (label : ℕ) (row : List ℕ) :
    (padRowProgram label).run row = padRow label row := rfl

/-- The numeric record writer. -/
def padRecord (leftLabel rightLabel : ℕ) (record : PlaneInput × (MarkRows × MarkRows)) :
    PlaneInput × (MarkRows × MarkRows) :=
  (record.1, (record.2.1.map (padRow leftLabel), record.2.2.map (padRow rightLabel)))

/-- The public record of a padded input is the padded record. -/
theorem padInput_publicRecord (input : FieldedInput P) :
    (padInput P input).publicRecord =
      padRecord P.leftFields.length P.rightFields.length input.publicRecord := by
  unfold FieldedInput.publicRecord padRecord
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [List.map_ofFn]
    congr 1
    funext v
    by_cases h : input.leftMarks v = [] <;>
      simp [padInput, padRow, h, padLeft, unitLeft, List.map_map, Function.comp_def]
  · simp only [List.map_ofFn]
    congr 1
    funext v
    by_cases h : input.rightMarks v = [] <;>
      simp [padInput, padRow, h, padRight, unitRight, List.map_map, Function.comp_def]

/-- A costed program for `padRecord`. -/
def padRecordProgram (leftLabel rightLabel : ℕ) :
    Program (PlaneInput × (MarkRows × MarkRows)) (PlaneInput × (MarkRows × MarkRows))
      canonicalRecordBits canonicalRecordBits := by
  let graph := projectFirst GraphBits_evenPad MarkPairBits_evenPad
  let pair := projectSecond GraphBits_evenPad MarkPairBits_evenPad
  let left := (mapFramedList (padRowProgram leftLabel)).comp ((projectFirst RowsBits_evenPad RowsBits_evenPad).comp pair)
  let right := (mapFramedList (padRowProgram rightLabel)).comp ((projectSecond RowsBits_evenPad RowsBits_evenPad).comp pair)
  exact graph.fanout (left.fanout right)

/-- The pad record program pads a public record. -/
@[simp] theorem padRecordProgram_run (leftLabel rightLabel : ℕ)
    (record : PlaneInput × (MarkRows × MarkRows)) :
    (padRecordProgram leftLabel rightLabel).run record = padRecord leftLabel rightLabel record := by
  simp [padRecordProgram, padRecord]

/-- **The costed writer of `padInput`.** -/
def padInputProgram :
    Program (FieldedInput P) (FieldedInput (padPresentation P))
      (fieldedInputBits P) (fieldedInputBits (padPresentation P)) := by
  let record := (padRecordProgram P.leftFields.length P.rightFields.length).comp
    (fieldedCanonicalRecordProgram P)
  let certified :=
    (record.transport (fun input : FieldedInput P => (padInput P input).publicRecord) (by
        intro input
        change (padRecordProgram _ _).run ((fieldedCanonicalRecordProgram P).run input) = _
        rw [fieldedCanonicalRecordProgram_run, padRecordProgram_run]
        exact (padInput_publicRecord P input).symm)).certifyOutput
      (fun input => (padInput P input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram (padPresentation P)).comp certified

/-- The padding program computes the padded input. -/
@[simp] theorem padInputProgram_run (input : FieldedInput P) :
    (padInputProgram P).run input = padInput P input := by
  apply FieldedInput.publicRecord_injective (padPresentation P)
  simp only [padInputProgram, Program.comp_run, certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

end SymPlGH.Evaluation.Parity
