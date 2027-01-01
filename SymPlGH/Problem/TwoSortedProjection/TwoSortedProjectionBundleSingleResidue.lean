module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette
public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkProgram

/-!
# The one-table-per-vertex degree-residue palette

The route's framed bipartite language chooses one field table from the
appropriate degree residue at each vertex. This module represents that
language as a proof-erased subset of the official fielded input. A
literal grade-zero left support field and a grade-zero constant-one
right field make the two-centre projection bundle a legal query. The
right unit is inserted by an actual polynomial-time record writer; the
exact value and scalar recovery are preserved.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators
open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Problem.GraphMatrix

/-- Put one actual right unary label after every right mark word. -/
def appendRightUnitMark {r q : ℕ} (P : Presentation r q)
    (unit : Fin P.rightFields.length) (input : FieldedInput P) : FieldedInput P where
  graph := input.graph
  leftMarks := input.leftMarks
  rightMarks := fun v => input.rightMarks v ++ [unit]

abbrev TwoSortedProjectionBundleSingleResidue.GraphBits :=
  bitizedEncoding encodePlaneInput encodePlaneInput_injective
open TwoSortedProjectionBundleSingleResidue
abbrev TwoSortedProjectionBundleSingleResidue.NatBits := natBitEncoding
abbrev TwoSortedProjectionBundleSingleResidue.RowBits := listBitEncoding NatBits
abbrev TwoSortedProjectionBundleSingleResidue.RowsBits := listBitEncoding RowBits
abbrev TwoSortedProjectionBundleSingleResidue.MarkPairBits := prodBitEncoding RowsBits RowsBits

/-- Numeric public record with one added right label per vertex. -/
def appendRightUnitRecord (label : ℕ)
    (record : PlaneInput × (MarkRows × MarkRows)) :
    PlaneInput × (MarkRows × MarkRows) :=
  (record.1, (record.2.1, record.2.2.map (fun row => row ++ [label])))

/-- The semantic insertion matches the literal public record writer. -/
theorem appendRightUnitMark_publicRecord {r q : ℕ}
    (P : Presentation r q) (unit : Fin P.rightFields.length)
    (input : FieldedInput P) :
    (appendRightUnitMark P unit input).publicRecord =
      appendRightUnitRecord unit.val input.publicRecord := by
  unfold FieldedInput.publicRecord appendRightUnitRecord
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  · simp only [appendRightUnitMark, List.map_ofFn,
      List.map_append]
    congr 1

/-- A standard-TM2 program for appending one fixed numeric label. -/
def appendRightUnitRowProgram (label : ℕ) :
    Program (List ℕ) (List ℕ) RowBits RowBits :=
  (appendSingletonFramedList NatBits).comp
    ((Program.identity RowBits).fanout
      (constant RowBits NatBits label))

/-- Running `appendRightUnitRowProgram` on `row` returns `row ++ [label]`. -/
@[simp] theorem appendRightUnitRowProgram_run
    (label : ℕ) (row : List ℕ) :
    (appendRightUnitRowProgram label).run row = row ++ [label] := by
  simp [appendRightUnitRowProgram]

/-- The costed record program preserves the graph and left mark rows. -/
def appendRightUnitRecordProgram (label : ℕ) :
    Program (PlaneInput × (MarkRows × MarkRows))
      (PlaneInput × (MarkRows × MarkRows))
      canonicalRecordBits canonicalRecordBits := by
  let graph := projectFirst GraphBits MarkPairBits
  let pair := projectSecond GraphBits MarkPairBits
  let left := (projectFirst RowsBits RowsBits).comp pair
  let right := (projectSecond RowsBits RowsBits).comp pair
  let changed := (mapFramedList (appendRightUnitRowProgram label)).comp right
  exact graph.fanout (left.fanout changed)

/-- Running `appendRightUnitRecordProgram` on `record` returns `appendRightUnitRecord label
    record`. -/
@[simp] theorem appendRightUnitRecordProgram_run
    (label : ℕ) (record : PlaneInput × (MarkRows × MarkRows)) :
    (appendRightUnitRecordProgram label).run record =
      appendRightUnitRecord label record := by
  simp [appendRightUnitRecordProgram, appendRightUnitRecord]

set_option backward.proofsInPublic true in
/-- A costed official fielded-input writer for the right unit mark. -/
def appendRightUnitInputProgram {r q : ℕ}
    (P : Presentation r q) (unit : Fin P.rightFields.length) :
    Program (FieldedInput P) (FieldedInput P)
      (fieldedInputBits P) (fieldedInputBits P) := by
  let record := (appendRightUnitRecordProgram unit.val).comp
    (fieldedCanonicalRecordProgram P)
  let certified :=
    (record.transport
      (fun input : FieldedInput P =>
        (appendRightUnitMark P unit input).publicRecord)
      (by
        intro input
        change (appendRightUnitRecordProgram unit.val).run
          ((fieldedCanonicalRecordProgram P).run input) = _
        rw [fieldedCanonicalRecordProgram_run,
          appendRightUnitRecordProgram_run]
        exact (appendRightUnitMark_publicRecord P unit input).symm))
      |>.certifyOutput (by
        intro input
        exact (appendRightUnitMark P unit input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram P).comp certified

/-- Running `appendRightUnitInputProgram` on `input` returns `appendRightUnitMark P unit input`. -/
@[simp] theorem appendRightUnitInputProgram_run {r q : ℕ}
    (P : Presentation r q) (unit : Fin P.rightFields.length)
    (input : FieldedInput P) :
    (appendRightUnitInputProgram P unit).run input =
      appendRightUnitMark P unit input := by
  apply FieldedInput.publicRecord_injective P
  simp only [appendRightUnitInputProgram, Program.comp_run,
    certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

/-- Each vertex carries exactly one label from its degree residue. -/
noncomputable def ResiduePalette.SingleLaw {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) (input : FieldedInput P) : Prop :=
  (∀ v, ∃ mark : Fin P.leftFields.length,
    input.leftMarks v = [mark] ∧
      R.left_grade mark = input.graph.val.leftDegree v % R.leftOrder) ∧
  (∀ v, ∃ mark : Fin P.rightFields.length,
    input.rightMarks v = [mark] ∧
      R.right_grade mark = input.graph.val.rightDegree v % R.rightOrder)

/-- A single-table legal input also satisfies the word-residue law. -/
theorem ResiduePalette.SingleLaw.to_law {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) (input : FieldedInput P)
    (h : R.SingleLaw input) : R.Law input := by
  constructor
  · intro v
    obtain ⟨mark, hmarks, hgrade⟩ := h.1 v
    rw [hmarks]
    simpa only [List.map_singleton, List.sum_singleton,
      Nat.mod_eq_of_lt (R.leftGrade_lt mark)] using hgrade
  · intro v
    obtain ⟨mark, hmarks, hgrade⟩ := h.2 v
    rw [hmarks]
    simpa only [List.map_singleton, List.sum_singleton,
      Nat.mod_eq_of_lt (R.rightGrade_lt mark)] using hgrade

/-- An official fielded input with one legal table at each vertex. -/
abbrev SingleResidueInput {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) := {input : FieldedInput P // R.SingleLaw input}

/-- The one-table predicate adds no bits to the official encoding. -/
noncomputable def singleResidueBits {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) :=
  BitEncoding.restrict (fieldedInputBits P) R.SingleLaw

/-- Exact value of a legal one-table-per-vertex input. -/
noncomputable def singleResidueValue {r q : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) (input : SingleResidueInput R) : P.field.K :=
  fieldedValue P input.val

/-- Forget the one-table promise while preserving the degree-residue
word promise. Both encoders print the identical official input word. -/
noncomputable def singleToWordResidueFiniteQuery {r q : ℕ}
    (P : Presentation r q) (R : ResiduePalette P) :
    StructuredFiniteQuery (singleResidueBits R) (residueInputBits R)
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (singleResidueValue R) (residueValue R) := by
  let writer := (Program.identity (fieldedInputBits P)).restrictInput
      (predicate := R.SingleLaw)
  have hcert : ∀ input : SingleResidueInput R, R.Law (writer.run input) := by
    intro input
    exact ResiduePalette.SingleLaw.to_law R input.val input.property
  let recovery : ProgramRecovery (singleResidueBits R) (residueInputBits R)
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (singleResidueValue R) (residueValue R) := {
    transformProgram := writer.certifyOutput hcert
    recoverProgram := projectSecond (singleResidueBits R)
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    correct := by
      intro input
      simp only [projectSecond_run]
      rfl
  }
  exact recovery.toStructuredFiniteQuery 0

end SymPlGH.TwoSorted
