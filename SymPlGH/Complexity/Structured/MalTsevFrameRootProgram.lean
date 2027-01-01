module

public import SymPlGH.Complexity.Structured.MalTsevFrameFirstPairProgram
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# Least co-prefix root from a supplied physical frame

The fixed finite domain is enumerated in increasing order. Each
candidate root scans the full physically framed co-prefix record list
for the requested coordinate and value. A filtered first occurrence
is consequently the least connected root. No semantic choice is
compiled into the machine: all scans are paid by the supplied record
frame and the fixed domain list.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFrameRootProgram.D (d : ℕ) := finBitEncoding d
open MalTsevFrameRootProgram
abbrev MalTsevFrameRootProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevFrameRootProgram.Pair (d : ℕ) := prodBitEncoding (Row d) (Row d)
abbrev MalTsevFrameRootProgram.Record (d : ℕ) :=
  prodBitEncoding natBitEncoding (Pair d)
abbrev MalTsevFrameRootProgram.Records (d : ℕ) := listBitEncoding (Record d)
abbrev MalTsevFrameRootProgram.Values (d : ℕ) := prodBitEncoding (D d) (D d)
abbrev MalTsevFrameRootProgram.Key (d : ℕ) :=
  prodBitEncoding natBitEncoding (Values d)
abbrev MalTsevFrameRootProgram.KeyData (d : ℕ) := ℕ × (Fin d × Fin d)
abbrev MalTsevFrameRootProgram.RecordData (d : ℕ) :=
  ℕ × (List (Fin d) × List (Fin d))
abbrev BaseData (d : ℕ) :=
  (ℕ × Fin d) × List (RecordData d)
abbrev MalTsevFrameRootProgram.Base (d : ℕ) :=
  prodBitEncoding (prodBitEncoding natBitEncoding (D d))
    (Records d)
abbrev MalTsevFrameRootProgram.Candidate (d : ℕ) :=
  prodBitEncoding (Base d) (D d)

/-- The finite disjunction over all physical records for one key. -/
def malTsevCoPrefixRecordExists {d : ℕ}
    (key : KeyData d) (records : List (RecordData d)) : Bool :=
  (records.map (malTsevCoPrefixRecordMatches key)).foldl
    (fun found matchResult => found || matchResult) false

/-- A standard-TM2 record scan with exact finite disjunction
semantics, including the empty list and empty domain. -/
noncomputable def malTsevCoPrefixRecordExistsProgram (d : ℕ) :
    Program (KeyData d × List (RecordData d)) Bool
      (prodBitEncoding (Key d) (Records d))
      boolBitEncoding :=
  anyBoolFramedListProgram.comp
    (retainedWordRow (malTsevCoPrefixRecordMatchesProgram d))

/-- The program decides whether some record matches the key. -/
@[simp] theorem malTsevCoPrefixRecordExistsProgram_run
    (d : ℕ) (key : KeyData d)
    (records : List (RecordData d)) :
    (malTsevCoPrefixRecordExistsProgram d).run
        (key, records) =
      malTsevCoPrefixRecordExists key records := by
  simp [malTsevCoPrefixRecordExistsProgram,
    malTsevCoPrefixRecordExists]

/-- The existence test returns true exactly when some record matches the key. -/
theorem malTsevCoPrefixRecordExists_eq_true_iff
    {d : ℕ} (key : KeyData d)
    (records : List (RecordData d)) :
    malTsevCoPrefixRecordExists key records = true ↔
      ∃ record ∈ records,
        malTsevCoPrefixRecordMatches key record = true := by
  simpa [malTsevCoPrefixRecordExists] using
    (anyBoolFramedListProgram_eq_true_iff
      (records.map (malTsevCoPrefixRecordMatches key)))

/-- One fixed root candidate is admitted exactly when the supplied
record list contains a pair from that root to the requested value. -/
def malTsevCoPrefixRootMatches {d : ℕ}
    (base : BaseData d) (root : Fin d) : Bool :=
  malTsevCoPrefixRecordExists
    (base.1.1, (root, base.1.2)) base.2

/-- A candidate-root check performs a source-paid scan of the
supplied record frame. -/
noncomputable def malTsevCoPrefixRootMatchesProgram (d : ℕ) :
    Program (BaseData d × Fin d) Bool
      (Candidate d) boolBitEncoding := by
  let B := Base d
  let F := D d
  let R := Records d
  let N := natBitEncoding
  let V := Values d
  let C := Candidate d
  let base : Program _ (BaseData d) C B :=
    projectFirst B F
  let root : Program _ (Fin d) C F :=
    projectSecond B F
  let query : Program _ (ℕ × Fin d) C
      (prodBitEncoding N F) :=
    (projectFirst (prodBitEncoding N F) R).comp base
  let index : Program _ ℕ C N :=
    (projectFirst N F).comp query
  let value : Program _ (Fin d) C F :=
    (projectSecond N F).comp query
  let records : Program _ (List (RecordData d)) C R :=
    (projectSecond (prodBitEncoding N F) R).comp base
  let key : Program _ (KeyData d) C (Key d) :=
    index.fanout (root.fanout value)
  exact (malTsevCoPrefixRecordExistsProgram d).comp
    (key.fanout records)

/-- The program decides whether the root matches the base data. -/
@[simp] theorem malTsevCoPrefixRootMatchesProgram_run
    (d : ℕ) (base : BaseData d) (root : Fin d) :
    (malTsevCoPrefixRootMatchesProgram d).run
        (base, root) =
      malTsevCoPrefixRootMatches base root := by
  simp [malTsevCoPrefixRootMatchesProgram,
    malTsevCoPrefixRootMatches]

/-- First surviving root in the domain's canonical increasing order. -/
def firstMalTsevCoPrefixRoot {d : ℕ}
    (base : BaseData d) : Option (Fin d) :=
  ((List.finRange d).filter
    (malTsevCoPrefixRootMatches base)).head?

/-- The machine enumerates all fixed-domain roots, tests each against
the physical records, and selects the first admitted root. -/
noncomputable def firstMalTsevCoPrefixRootProgram (d : ℕ) :
    Program (BaseData d) (Option (Fin d))
      (Base d) (optionBitEncoding (D d)) := by
  let B := Base d
  let F := D d
  let C := Candidate d
  let enriched : Program _ (List (BaseData d × Fin d))
      B (listBitEncoding C) :=
    (retainedWordRow (Program.identity C)).comp
      ((Program.identity B).fanout
        (constant B (listBitEncoding F) (List.finRange d)))
  let accepted : Program _ (List (BaseData d × Fin d))
      B (listBitEncoding C) :=
    (filterFramedList
      (malTsevCoPrefixRootMatchesProgram d)).comp enriched
  let roots : Program _ (List (Fin d)) B
      (listBitEncoding F) :=
    (mapFramedList (projectSecond B F)).comp accepted
  exact (selectOptionalFramedList F).comp
    ((constant B natBitEncoding 0).fanout roots)

/-- The program returns the least matching root. -/
@[simp] theorem firstMalTsevCoPrefixRootProgram_run
    (d : ℕ) (base : BaseData d) :
    (firstMalTsevCoPrefixRootProgram d).run base =
      firstMalTsevCoPrefixRoot base := by
  have hmap :
      ((((List.finRange d).map fun root => (base, root)).filter
          (malTsevCoPrefixRootMatchesProgram d).run).map
            Prod.snd) =
        (List.finRange d).filter
          (malTsevCoPrefixRootMatches base) := by
    generalize List.finRange d = roots
    induction roots with
    | nil => rfl
    | cons root roots ih =>
        simp only [List.map_cons, List.filter_cons,
          malTsevCoPrefixRootMatchesProgram_run]
        by_cases h : malTsevCoPrefixRootMatches base root <;>
          simp [h, ih]
  simp only [firstMalTsevCoPrefixRootProgram,
    Program.comp_run, Program.fanout_run, constant_run,
    retainedWordRow_run, filterFramedList_run,
    mapFramedList_run, selectOptionalFramedList_run,
    Program.identity_run]
  have hproj : (projectSecond (Base d) (D d)).run =
      (Prod.snd : BaseData d × Fin d → Fin d) := by
    funext pair
    rfl
  rw [hproj, hmap]
  simp only [firstMalTsevCoPrefixRoot,
    List.head?_eq_getElem?]

/-- Under a supplied semantic frame, a printed root candidate is
genuinely connected to the requested value. -/
theorem firstMalTsevCoPrefixRoot_sound
    {d : ℕ} (base : BaseData d) (root : Fin d)
    (hroot : firstMalTsevCoPrefixRoot base = some root) :
    malTsevCoPrefixRecordExists
      (base.1.1, (root, base.1.2)) base.2 = true := by
  have hmem : root ∈ (List.finRange d).filter
      (malTsevCoPrefixRootMatches base) := by
    exact List.mem_of_mem_head? (by
      simpa [Option.mem_def, firstMalTsevCoPrefixRoot]
        using hroot)
  exact (List.mem_filter.mp hmem).2

end SymPlGH.Complexity.Structured
