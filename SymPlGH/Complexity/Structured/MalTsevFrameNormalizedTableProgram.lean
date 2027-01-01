module

public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedRowProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixProgram
public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalShortRowsProgram

/-!
# Source-paid normalized frame table

One physical marker pays for every coordinate. The supplied frame
rows pay for the co-prefix record writer. Each canonical coordinate/
value key then scans those records and prints either its deterministic
normalized row or the short absence row. The first supplied frame
row is retained as an optional base witness.

The program is polynomial-time on every encoded input. Logical
correctness as a witness table requires canonical full-length frame
rows, the semantic frame condition, a Mal'tsev operation, and relation
preservation; those hypotheses are not baked into the machine.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFrameNormalizedTableProgram.D (d : ℕ) := finBitEncoding d
open MalTsevFrameNormalizedTableProgram
abbrev MalTsevFrameNormalizedTableProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevFrameNormalizedTableProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevFrameNormalizedTableProgram.Pair (d : ℕ) := prodBitEncoding (Row d) (Row d)
abbrev MalTsevFrameNormalizedTableProgram.Record (d : ℕ) :=
  prodBitEncoding natBitEncoding (Pair d)
abbrev MalTsevFrameNormalizedTableProgram.Records (d : ℕ) := listBitEncoding (Record d)
abbrev MalTsevFrameNormalizedTableProgram.Key (d : ℕ) :=
  prodBitEncoding natBitEncoding (D d)
abbrev MalTsevFrameNormalizedTableProgram.Keys (d : ℕ) := listBitEncoding (Key d)
abbrev MalTsevFrameNormalizedTableProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevFrameNormalizedTableProgram.Input (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevFrameNormalizedTableProgram.Output (d : ℕ) :=
  prodBitEncoding (prodBitEncoding (Keys d) (Rows d))
    (optionBitEncoding (Row d))
abbrev MalTsevFrameNormalizedTableProgram.RecordData (d : ℕ) :=
  ℕ × (List (Fin d) × List (Fin d))

/-- Exact pure specification of the physical table. The domain-zero
case has no query keys, so no default domain state is needed. -/
def malTsevFrameNormalizedShortTable (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (frames : List (List (Fin d))) :
    (List (ℕ × Fin d) × List (List (Fin d))) ×
      Option (List (Fin d)) :=
  let keys := allMalTsevWitnessKeys markers.length d
  let records := malTsevFrameCoPrefixRecords markers.length frames
  let rows := keys.map fun key =>
    if h : 0 < d then
      malTsevFrameNormalizedRow ⟨0, h⟩ operation records key
    else []
  ((keys, rows), frames.head?)

/-- Source-paid standard-TM2 printer for the complete normalized
short-row table, including an optional supplied base row. -/
noncomputable def malTsevFrameNormalizedShortTableProgram (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List Unit × List (List (Fin d)))
      ((List (ℕ × Fin d) × List (List (Fin d))) ×
        Option (List (Fin d)))
      (Input d) (Output d) := by
  let F := D d
  let R := Row d
  let Rs := Rows d
  let Rec := Records d
  let K := Key d
  let Ks := Keys d
  let In := Input d
  let markers : Program _ (List Unit) In Markers :=
    projectFirst Markers Rs
  let frames : Program _ (List (List (Fin d))) In Rs :=
    projectSecond Markers Rs
  let records : Program _ (List (RecordData d)) In Rec :=
    malTsevFrameCoPrefixProgram d
  let keys : Program _ (List (ℕ × Fin d)) In Ks :=
    (malTsevWitnessPhysicalKeysProgram d).comp markers
  let rowClient : Program
      (List (RecordData d) × (ℕ × Fin d))
      (List (Fin d))
      (prodBitEncoding Rec K) R := by
    if h : 0 < d then
      exact malTsevFrameNormalizedRowProgram d
        ⟨0, h⟩ operation
    else
      exact constant (prodBitEncoding Rec K) R []
  let rows : Program _ (List (List (Fin d))) In Rs :=
    (retainedWordRow rowClient).comp
      (records.fanout keys)
  let base : Program _ (Option (List (Fin d))) In
      (optionBitEncoding R) :=
    (selectOptionalFramedList R).comp
      ((constant In natBitEncoding 0).fanout frames)
  exact (keys.fanout rows).fanout base

/-- The program computes the normalized short table of the frame. -/
@[simp] theorem malTsevFrameNormalizedShortTableProgram_run
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (frames : List (List (Fin d))) :
    (malTsevFrameNormalizedShortTableProgram d operation).run
        (markers, frames) =
      malTsevFrameNormalizedShortTable d operation
        markers frames := by
  simp only [malTsevFrameNormalizedShortTableProgram,
    Program.fanout_run, Program.comp_run,
    retainedWordRow_run, constant_run,
    malTsevFrameCoPrefixProgram_run,
    malTsevWitnessPhysicalKeysProgram_run,
    selectOptionalFramedList_run]
  simp only [malTsevFrameNormalizedShortTable]
  split_ifs with h
  · simp [malTsevFrameNormalizedRowProgram_run,
      List.head?_eq_getElem?]
  · simp [List.head?_eq_getElem?]

/-- The row count is exactly `n*d`, including absent short rows. -/
theorem malTsevFrameNormalizedShortTable_rowCount
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (frames : List (List (Fin d))) :
    (malTsevFrameNormalizedShortTable d operation
      markers frames).1.2.length = markers.length * d := by
  simp [malTsevFrameNormalizedShortTable,
    allMalTsevWitnessKeys_length]

end SymPlGH.Complexity.Structured
