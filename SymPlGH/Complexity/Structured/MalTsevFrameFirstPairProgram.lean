module

public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Natural

/-!
# First physical co-prefix pair for a fixed coordinate and value pair

The upstream writer lists ordered co-prefix records. This selector
retains one typed value key, checks each record using optional row
lookups, filters matching records, and returns the first. Every scan
and copy is driven by the supplied framed record list. Empty lists
and malformed short rows yield `none` rather than a chosen default
domain state.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFrameFirstPairProgram.D (d : ℕ) := finBitEncoding d
open MalTsevFrameFirstPairProgram
abbrev MalTsevFrameFirstPairProgram.KeyData (d : ℕ) := ℕ × (Fin d × Fin d)
abbrev MalTsevFrameFirstPairProgram.RecordData (d : ℕ) :=
  ℕ × (List (Fin d) × List (Fin d))
abbrev MalTsevFrameFirstPairProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevFrameFirstPairProgram.Pair (d : ℕ) := prodBitEncoding (Row d) (Row d)
abbrev MalTsevFrameFirstPairProgram.Record (d : ℕ) :=
  prodBitEncoding natBitEncoding (Pair d)
abbrev MalTsevFrameFirstPairProgram.Values (d : ℕ) := prodBitEncoding (D d) (D d)
abbrev MalTsevFrameFirstPairProgram.Key (d : ℕ) :=
  prodBitEncoding natBitEncoding (Values d)
abbrev MalTsevFrameFirstPairProgram.Input (d : ℕ) :=
  prodBitEncoding (Key d) (Record d)
abbrev MalTsevFrameFirstPairProgram.Records (d : ℕ) := listBitEncoding (Record d)

/-- Total record match: the index must agree and both row entries
must be present and equal to the requested values. -/
def malTsevCoPrefixRecordMatches {d : ℕ}
    (key : ℕ × (Fin d × Fin d))
    (record : ℕ × (List (Fin d) × List (Fin d))) : Bool :=
  decide (key.1 = record.1) &&
    decide (record.2.1[key.1]? = some key.2.1) &&
    decide (record.2.2[key.1]? = some key.2.2)

/-- Fixed-domain optional-value comparison. The finite domain is
`Option (Fin d) × Option (Fin d)`, even when `d=0`. -/
noncomputable def equalOptionalFin (d : ℕ) :
    Program (Option (Fin d) × Option (Fin d)) Bool
      (prodBitEncoding (optionBitEncoding (D d))
        (optionBitEncoding (D d))) boolBitEncoding :=
  ofFiniteDomain _ _ (fun pair => decide (pair.1 = pair.2))

/-- Check one retained key against one physically framed co-prefix
record in standard-TM2 time. -/
noncomputable def malTsevCoPrefixRecordMatchesProgram (d : ℕ) :
    Program
      ((ℕ × (Fin d × Fin d)) ×
        (ℕ × (List (Fin d) × List (Fin d))))
      Bool (Input d) boolBitEncoding := by
  let N := natBitEncoding
  let F := D d
  let R := Row d
  let V := Values d
  let K := Key d
  let P := Pair d
  let Rec := Record d
  let In := Input d
  let O := optionBitEncoding F
  let key : Program _ _ In K := projectFirst K Rec
  let record : Program _ _ In Rec := projectSecond K Rec
  let keyIndex : Program _ ℕ In N :=
    (projectFirst N V).comp key
  let values : Program _ (Fin d × Fin d) In V :=
    (projectSecond N V).comp key
  let left : Program _ (Fin d) In F :=
    (projectFirst F F).comp values
  let right : Program _ (Fin d) In F :=
    (projectSecond F F).comp values
  let recordIndex : Program _ ℕ In N :=
    (projectFirst N P).comp record
  let rows : Program _ (List (Fin d) × List (Fin d)) In P :=
    (projectSecond N P).comp record
  let first : Program _ (List (Fin d)) In R :=
    (projectFirst R R).comp rows
  let second : Program _ (List (Fin d)) In R :=
    (projectSecond R R).comp rows
  let firstAt : Program _ (Option (Fin d)) In O :=
    (selectOptionalFramedList F).comp
      (keyIndex.fanout first)
  let secondAt : Program _ (Option (Fin d)) In O :=
    (selectOptionalFramedList F).comp
      (keyIndex.fanout second)
  let wantedLeft : Program _ (Option (Fin d)) In O :=
    (ofFiniteDomain F O some).comp left
  let wantedRight : Program _ (Option (Fin d)) In O :=
    (ofFiniteDomain F O some).comp right
  let indexMatches : Program _ Bool In boolBitEncoding :=
    equal.comp (keyIndex.fanout recordIndex)
  let leftMatches : Program _ Bool In boolBitEncoding :=
    (equalOptionalFin d).comp (firstAt.fanout wantedLeft)
  let rightMatches : Program _ Bool In boolBitEncoding :=
    (equalOptionalFin d).comp (secondAt.fanout wantedRight)
  exact andBoolProgram.comp
    ((andBoolProgram.comp
      (indexMatches.fanout leftMatches)).fanout rightMatches)

/-- The program decides whether the record matches the key. -/
@[simp] theorem malTsevCoPrefixRecordMatchesProgram_run
    (d : ℕ) (key : ℕ × (Fin d × Fin d))
    (record : ℕ × (List (Fin d) × List (Fin d))) :
    (malTsevCoPrefixRecordMatchesProgram d).run
        (key, record) =
      malTsevCoPrefixRecordMatches key record := by
  simp [malTsevCoPrefixRecordMatchesProgram,
    malTsevCoPrefixRecordMatches, equalOptionalFin,
    andBoolProgram, ofFiniteDomain]
  rfl

/-- The first ordered supplied record matching the requested
coordinate and two values. -/
def firstMalTsevCoPrefixRecord {d : ℕ}
    (key : KeyData d)
    (records : List (RecordData d)) :
    Option (RecordData d) :=
  (records.filter (malTsevCoPrefixRecordMatches key)).head?

/-- Selection returns a supplied record that matches all three
fields of the requested coordinate/value key. -/
theorem firstMalTsevCoPrefixRecord_sound
    {d : ℕ} (key : KeyData d)
    (records : List (RecordData d))
    (record : RecordData d)
    (hselected : firstMalTsevCoPrefixRecord key records =
      some record) :
    record ∈ records ∧
      malTsevCoPrefixRecordMatches key record = true := by
  have hmem : record ∈ records.filter
      (malTsevCoPrefixRecordMatches key) := by
    exact List.mem_of_mem_head? (by
      simpa [Option.mem_def, firstMalTsevCoPrefixRecord]
        using hselected)
  exact List.mem_filter.mp hmem

/-- Every supplied matching record makes the selector defined. -/
theorem firstMalTsevCoPrefixRecord_isSome_iff
    {d : ℕ} (key : KeyData d)
    (records : List (RecordData d)) :
    (firstMalTsevCoPrefixRecord key records).isSome = true ↔
      ∃ record ∈ records,
        malTsevCoPrefixRecordMatches key record = true := by
  constructor
  · intro hsome
    cases hlist : records.filter (malTsevCoPrefixRecordMatches key) with
    | nil => simp [firstMalTsevCoPrefixRecord, hlist] at hsome
    | cons record rest =>
        have hs := firstMalTsevCoPrefixRecord_sound key records
          record (by simp [firstMalTsevCoPrefixRecord, hlist])
        exact ⟨record, hs⟩
  · rintro ⟨record, hmem, hmatch⟩
    have hfilter : record ∈ records.filter
        (malTsevCoPrefixRecordMatches key) :=
      List.mem_filter.mpr ⟨hmem, hmatch⟩
    have hne : records.filter
        (malTsevCoPrefixRecordMatches key) ≠ [] :=
      List.ne_nil_of_mem hfilter
    exact Option.isSome_iff_ne_none.mpr (by
      simpa [firstMalTsevCoPrefixRecord, List.head?_eq_none_iff]
        using hne)

/-- Source-paid standard-TM2 first-match scan. The output is optional
because the finite domain may be empty and a row may be short. -/
noncomputable def firstMalTsevCoPrefixRecordProgram (d : ℕ) :
    Program (KeyData d × List (RecordData d))
      (Option (RecordData d))
      (prodBitEncoding (Key d) (Records d))
      (optionBitEncoding (Record d)) := by
  let K := Key d
  let R := Record d
  let In := prodBitEncoding K (Records d)
  let enriched : Program _ (List (KeyData d × RecordData d))
      In (listBitEncoding (Input d)) :=
    retainedWordRow (Program.identity (Input d))
  let accepted : Program _ (List (KeyData d × RecordData d))
      In (listBitEncoding (Input d)) :=
    (filterFramedList
      (malTsevCoPrefixRecordMatchesProgram d)).comp enriched
  let records : Program _ (List (RecordData d))
      In (Records d) :=
    (mapFramedList (projectSecond K R)).comp accepted
  exact (selectOptionalFramedList R).comp
    ((constant In natBitEncoding 0).fanout records)

/-- The program returns the first record matching the key. -/
@[simp] theorem firstMalTsevCoPrefixRecordProgram_run
    (d : ℕ) (key : KeyData d)
    (records : List (RecordData d)) :
    (firstMalTsevCoPrefixRecordProgram d).run
        (key, records) =
      firstMalTsevCoPrefixRecord key records := by
  have hmap :
      (((records.map fun record => (key, record)).filter
          (malTsevCoPrefixRecordMatchesProgram d).run).map
            Prod.snd) =
        records.filter (malTsevCoPrefixRecordMatches key) := by
    induction records with
    | nil => rfl
    | cons record records ih =>
        simp only [List.map_cons, List.filter_cons,
          malTsevCoPrefixRecordMatchesProgram_run]
        by_cases h : malTsevCoPrefixRecordMatches key record <;>
          simp [h, ih]
  simp only [firstMalTsevCoPrefixRecordProgram,
    Program.comp_run, Program.fanout_run, constant_run,
    retainedWordRow_run, filterFramedList_run,
    mapFramedList_run, selectOptionalFramedList_run,
    Program.identity_run]
  have hproj : (projectSecond (Key d) (Record d)).run =
      (Prod.snd : KeyData d × RecordData d → RecordData d) := by
    funext pair
    rfl
  rw [hproj, hmap]
  simp only [firstMalTsevCoPrefixRecord,
    List.head?_eq_getElem?]

end SymPlGH.Complexity.Structured
