module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicAlgorithmIff
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import PlanarHom.RuntimePolynomialEvaluationMachines
public import PlanarHom.LocalListRecode
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.LocalProgramBridge

/-!
# Costed insertion of empty field rows

The fielded input syntax contains one mark row per vertex on each
shore, even when no mark is present. This writer reads the two paid
unary shore counts, prints the corresponding empty rows, certifies
their lengths and serializes the resulting typed fielded input.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

noncomputable section

abbrev U_twoSortedEmptyFieldWriter := unaryNatBitEncoding
abbrev TwoSortedEmptyFieldWriter.N := natBitEncoding
open TwoSortedEmptyFieldWriter
abbrev TwoSortedEmptyFieldWriter.rowsBits := listBitEncoding (listBitEncoding N)

theorem TwoSortedEmptyFieldWriter.sourceRowsToLocal :
    FP BitEncoding.nat.list.list (BitEncoding.ofLocal rowsBits)
      (id : MarkRows → MarkRows) := by
  let localRow := BitEncoding.ofLocal (listBitEncoding N)
  let mapRows := PlanarHom.ListMapMachines.fp_map
    BitEncoding.nat.list localRow id
      (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  have h := mapRows.comp (PlanarHom.LocalListRecode.fp_recode localRow)
  exact h.congr (by intro rows; simp)

/-- Source-paid unary replication of empty mark rows, followed by
recoding into the canonical nested-list word. -/
def emptyMarkRowsProgram :
    Program ℕ MarkRows U_twoSortedEmptyFieldWriter rowsBits := by
  have hunary : FP (BitEncoding.ofLocal U_twoSortedEmptyFieldWriter)
      BitEncoding.unaryNat id :=
    PlanarHom.SourceUnaryRecode.fp_recode
  have hpair : FP (BitEncoding.ofLocal U_twoSortedEmptyFieldWriter)
      (BitEncoding.unaryNat.prod BitEncoding.nat.list)
      (fun n => (n, ([] : List ℕ))) :=
    hunary.pair (fp_const _ _ [])
  have hrows : FP (BitEncoding.ofLocal U_twoSortedEmptyFieldWriter)
      (BitEncoding.ofLocal rowsBits)
      (fun n => List.replicate n ([] : List ℕ)) :=
    (hpair.comp
      (PlanarHom.RuntimePolynomialEvaluationMachines.fp_replicate
        BitEncoding.nat.list)).comp sourceRowsToLocal
  exact hrows.toLocalProgram rowsBits (by intro _; rfl)

/-- Running `emptyMarkRowsProgram` on `count` returns `List.replicate count ([] : List ℕ)`. -/
@[simp] theorem emptyMarkRowsProgram_run (count : ℕ) :
    emptyMarkRowsProgram.run count =
      List.replicate count ([] : List ℕ) := rfl

/-- The fielded record of a plane input with all mark rows empty. -/
def emptyFieldedRecord
    (graph : PlaneInput) : PlaneInput × (MarkRows × MarkRows) :=
  (graph,
    (List.replicate graph.val.leftVertices [],
      List.replicate graph.val.rightVertices []))

/-- The empty fielded record is valid. -/
theorem emptyFieldedRecord_valid
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (graph : PlaneInput) :
    FieldedRecordValid P (emptyFieldedRecord graph) := by
  simp [FieldedRecordValid, emptyFieldedRecord]

/-- The public graph word produces a certified numeric fielded record
with exactly one empty row for each vertex. -/
def emptyFieldedRecordProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program PlaneInput (CertifiedFieldedRecord P)
      publicInputBits
      (SymPlGH.BitEncoding.restrict canonicalRecordBits
        (FieldedRecordValid P)) := by
  let numeric := PlaneInput.publicToNumericProgram
  let left := (emptyMarkRowsProgram.comp GraphCode.leftCountProgram).comp
    numeric
  let right := (emptyMarkRowsProgram.comp GraphCode.rightCountProgram).comp
    numeric
  let record : Program PlaneInput
      (PlaneInput × (MarkRows × MarkRows))
      publicInputBits canonicalRecordBits :=
    (Program.identity publicInputBits).fanout (left.fanout right)
  exact (record.transport emptyFieldedRecord (by intro _; rfl)).certifyOutput
    (emptyFieldedRecord_valid P)

/-- Running `emptyFieldedRecordProgram` on `graph` returns `⟨emptyFieldedRecord graph,
    emptyFieldedRecord_valid P graph⟩`. -/
@[simp] theorem emptyFieldedRecordProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (graph : PlaneInput) :
    (emptyFieldedRecordProgram P).run graph =
      ⟨emptyFieldedRecord graph, emptyFieldedRecord_valid P graph⟩ := by
  apply Subtype.ext
  rfl

/-- Insert empty mark rows in the exact bitized fielded encoding. -/
def noFieldsInputProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program PlaneInput (FieldedInput P)
      publicInputBits (fieldedInputBits P) :=
  (certifiedRecordToFieldedProgram P).comp
    (emptyFieldedRecordProgram P)

/-- The writer produces the fielded input of a graph with no fields. -/
@[simp] theorem noFieldsInputProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (graph : PlaneInput) :
    (noFieldsInputProgram P).run graph = noFieldsInput P graph := by
  apply FieldedInput.publicRecord_injective P
  change (((emptyFieldedRecordProgram P).run graph).toFieldedInput).publicRecord =
    (noFieldsInput P graph).publicRecord
  rw [CertifiedFieldedRecord.toFieldedInput_publicRecord,
    emptyFieldedRecordProgram_run]
  simp [emptyFieldedRecord, FieldedInput.publicRecord, noFieldsInput]

end
end SymPlGH.TwoSorted
