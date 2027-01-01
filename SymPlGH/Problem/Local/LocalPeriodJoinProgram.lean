module

public import SymPlGH.Problem.Local.LocalPeriodJoin
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Encoding neutral joins of marked graphs

The plane join is written on the graph record. The reader retains the
old mark rows and appends one empty row on each shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r}

private theorem snoc_empty_markRows {n labels : ℕ} (marks : Fin n → List (Fin labels)) :
    List.ofFn (fun v : Fin (n + 1) =>
      (Fin.snoc (α := fun _ => List (Fin labels)) marks [] v).map Fin.val) =
      List.ofFn (fun v => (marks v).map Fin.val) ++ [[]] := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

/-- The public record of a neutral join appends an empty mark list on each shore. -/
theorem FieldedInput.publicRecord_neutralJoin (input : FieldedInput P) (period : ℕ) :
    (input.neutralJoin period).publicRecord =
      (input.graph.neutralJoin period, (input.publicRecord.2.1 ++ [[]], input.publicRecord.2.2 ++ [[]])) :=
  Prod.ext rfl (Prod.ext (snoc_empty_markRows input.leftMarks) (snoc_empty_markRows input.rightMarks))

abbrev Row_localPeriodJoinProgram := listBitEncoding natBitEncoding
abbrev Rows_localPeriodJoinProgram := listBitEncoding Row_localPeriodJoinProgram

def appendEmptyMarkRowProgram : Program MarkRows MarkRows Rows_localPeriodJoinProgram Rows_localPeriodJoinProgram :=
  (appendSingletonFramedList Row_localPeriodJoinProgram).comp
    ((Program.identity Rows_localPeriodJoinProgram).fanout (constant Rows_localPeriodJoinProgram Row_localPeriodJoinProgram []))

theorem appendEmptyMarkRowProgram_run (rows : MarkRows) :
    appendEmptyMarkRowProgram.run rows = rows ++ [[]] := by
  simp [appendEmptyMarkRowProgram]

/-- The neutral join on the official encoding, including all vertex
marks and the empty mark word at each of its two new centres. -/
def neutralJoinFieldedProgram (P : Presentation l r) (period : ℕ) :
    Program (FieldedInput P) (FieldedInput P) (fieldedInputBits P) (fieldedInputBits P) := by
  let graph := (flaggedReplicationProgram 1 period).comp PlaneInput.completionCouponSupportProgram
  let marks := (projectSecond publicInputBits (prodBitEncoding Rows_localPeriodJoinProgram Rows_localPeriodJoinProgram)).comp
    (fieldedCanonicalRecordProgram P)
  let left := appendEmptyMarkRowProgram.comp (projectFirst Rows_localPeriodJoinProgram Rows_localPeriodJoinProgram)
  let right := appendEmptyMarkRowProgram.comp (projectSecond Rows_localPeriodJoinProgram Rows_localPeriodJoinProgram)
  let raw := (graph.comp (fieldedGraphProgram P)).fanout ((left.fanout right).comp marks)
  have exactRecord (input : FieldedInput P) : raw.run input = (input.neutralJoin period).publicRecord := by
    change (graph.run ((fieldedGraphProgram P).run input),
      (appendEmptyMarkRowProgram.run (marks.run input).1,
        appendEmptyMarkRowProgram.run (marks.run input).2)) = _
    have read : marks.run input = input.publicRecord.2 := by
      change ((fieldedCanonicalRecordProgram P).run input).2 = _
      rw [fieldedCanonicalRecordProgram_run]
    rw [read, fieldedGraphProgram_run, appendEmptyMarkRowProgram_run, appendEmptyMarkRowProgram_run,
      input.publicRecord_neutralJoin]
    rfl
  let checked := raw.certifyOutput (fun input =>
    exactRecord input ▸ (input.neutralJoin period).publicRecord_valid)
  exact ((certifiedRecordToFieldedProgram P).comp checked).transport
    (fun input => input.neutralJoin period) (fun input => by
      apply FieldedInput.publicRecord_injective P
      change (CertifiedFieldedRecord.toFieldedInput (checked.run input)).publicRecord = _
      rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
      exact exactRecord input)

/-- Running `neutralJoinFieldedProgram` on `input` returns `input.neutralJoin period`. -/
@[simp] theorem neutralJoinFieldedProgram_run (P : Presentation l r) (period : ℕ)
    (input : FieldedInput P) :
    (neutralJoinFieldedProgram P period).run input = input.neutralJoin period := rfl

end SymPlGH.TwoSorted
