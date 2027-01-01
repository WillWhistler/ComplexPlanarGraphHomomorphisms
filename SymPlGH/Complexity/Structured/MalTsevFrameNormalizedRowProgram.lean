module

public import SymPlGH.Complexity.Structured.MalTsevFrameRootProgram
public import SymPlGH.Complexity.Structured.MalTsevPointwiseProgram
public import SymPlGH.Complexity.Structured.Option

/-!
# Printing a normalized row from physical frame records

For a requested coordinate and value, the scanner chooses the least
connected root, the first self-pair at that root as an anchor, and
the first root-to-value pair. A fixed finite Mal'tsev table is then
applied pointwise. The absence case prints the short row `[]`.

The construction is total on arbitrary physical records; the frame
and preservation hypotheses are required only for the later theorem
that interprets its full-length rows as coherent relation witnesses.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFrameNormalizedRowProgram.D (d : ℕ) := finBitEncoding d
open MalTsevFrameNormalizedRowProgram
abbrev MalTsevFrameNormalizedRowProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevFrameNormalizedRowProgram.Pair (d : ℕ) := prodBitEncoding (Row d) (Row d)
abbrev MalTsevFrameNormalizedRowProgram.Record (d : ℕ) :=
  prodBitEncoding natBitEncoding (Pair d)
abbrev MalTsevFrameNormalizedRowProgram.Records (d : ℕ) := listBitEncoding (Record d)
abbrev MalTsevFrameNormalizedRowProgram.Values (d : ℕ) := prodBitEncoding (D d) (D d)
abbrev MalTsevFrameNormalizedRowProgram.Key (d : ℕ) :=
  prodBitEncoding natBitEncoding (Values d)
abbrev MalTsevFrameNormalizedRowProgram.Query (d : ℕ) :=
  prodBitEncoding natBitEncoding (D d)
abbrev MalTsevFrameNormalizedRowProgram.Input (d : ℕ) :=
  prodBitEncoding (Records d) (Query d)
abbrev MalTsevFrameNormalizedRowProgram.RecordData (d : ℕ) :=
  ℕ × (List (Fin d) × List (Fin d))

/-- Pure exact specification of the selected row for a fixed
positive domain. All three choices are first occurrences in
physically specified finite orders. -/
def malTsevFrameNormalizedRow {d : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (records : List (RecordData d))
    (query : ℕ × Fin d) : List (Fin d) :=
  let root :=
    (firstMalTsevCoPrefixRoot (query, records)).getD default
  let anchor :=
    (firstMalTsevCoPrefixRecord
      (query.1, (root, root)) records).getD (0, ([], []))
  let pair :=
    (firstMalTsevCoPrefixRecord
      (query.1, (root, query.2)) records).getD (0, ([], []))
  if malTsevCoPrefixRecordExists
      (query.1, (query.2, query.2)) records then
    (anchor.2.1.mapIdx fun index first =>
      (first, pair.2.1[index]?.getD default)).mapIdx
        (fun index entry => operation entry.1 entry.2
          (pair.2.2[index]?.getD default))
  else []

/-- The absent-state sentinel is a plain empty record and uses no
default domain element. -/
def emptyRecord (d : ℕ) : RecordData d :=
  (0, ([], []))

/-- Source-paid implementation of the deterministic row selector.
Each key scans only the supplied co-prefix records. -/
noncomputable def malTsevFrameNormalizedRowProgram (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (List (RecordData d) × (ℕ × Fin d))
      (List (Fin d)) (Input d) (Row d) := by
  let F := D d
  let N := natBitEncoding
  let R := Row d
  let P := Pair d
  let Rec := Record d
  let Rs := Records d
  let Q := Query d
  let K := Key d
  let In := Input d
  let records : Program _ (List (RecordData d)) In Rs :=
    projectFirst Rs Q
  let query : Program _ (ℕ × Fin d) In Q :=
    projectSecond Rs Q
  let index : Program _ ℕ In N :=
    (projectFirst N F).comp query
  let value : Program _ (Fin d) In F :=
    (projectSecond N F).comp query
  let rootOption : Program _ (Option (Fin d)) In
      (optionBitEncoding F) :=
    (firstMalTsevCoPrefixRootProgram d).comp
      (query.fanout records)
  let root : Program _ (Fin d) In F :=
    (optionGetD F default).comp rootOption
  let anchorKey : Program _ (ℕ × (Fin d × Fin d))
      In K := index.fanout (root.fanout root)
  let pairKey : Program _ (ℕ × (Fin d × Fin d))
      In K := index.fanout (root.fanout value)
  let selfKey : Program _ (ℕ × (Fin d × Fin d))
      In K := index.fanout (value.fanout value)
  let anchorRecord : Program _ (RecordData d) In Rec :=
    (optionGetD Rec (emptyRecord d)).comp
      ((firstMalTsevCoPrefixRecordProgram d).comp
        (anchorKey.fanout records))
  let pairRecord : Program _ (RecordData d) In Rec :=
    (optionGetD Rec (emptyRecord d)).comp
      ((firstMalTsevCoPrefixRecordProgram d).comp
        (pairKey.fanout records))
  let firstOf : Program (RecordData d)
      (List (Fin d)) Rec R :=
    (projectFirst R R).comp (projectSecond N P)
  let secondOf : Program (RecordData d)
      (List (Fin d)) Rec R :=
    (projectSecond R R).comp (projectSecond N P)
  let anchor : Program _ (List (Fin d)) In R :=
    firstOf.comp anchorRecord
  let first : Program _ (List (Fin d)) In R :=
    firstOf.comp pairRecord
  let second : Program _ (List (Fin d)) In R :=
    secondOf.comp pairRecord
  let pointwise : Program _ (List (Fin d)) In R :=
    (malTsevPointwiseProgram d default operation).comp
      ((anchor.fanout first).fanout second)
  let present : Program _ Bool In boolBitEncoding :=
    (malTsevCoPrefixRecordExistsProgram d).comp
      (selfKey.fanout records)
  let absent : Program _ (List (Fin d)) In R :=
    constant In R []
  exact (selectByBool R).comp
    (present.fanout (pointwise.fanout absent))

/-- The program computes the normalized frame row for the queried coordinate and value. -/
@[simp] theorem malTsevFrameNormalizedRowProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (records : List (RecordData d))
    (query : ℕ × Fin d) :
    (malTsevFrameNormalizedRowProgram d default operation).run
        (records, query) =
      malTsevFrameNormalizedRow default operation
        records query := by
  simp [malTsevFrameNormalizedRowProgram,
    malTsevFrameNormalizedRow, emptyRecord,
    malTsevPointwiseProgram_run]

end SymPlGH.Complexity.Structured
