module

public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessKeyClosure
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Source-paid filtering of full witnesses by a projected constraint

A framed list of allowed projected keys represents one finite support
constraint. Each candidate full assignment is projected through a
framed coordinate list, checked against that support table, and kept
or discarded without changing its full row. This is the `U_i` step
in Dyer–Richerby constraint insertion, before the pinned class split.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevProjectedWitnessFilter.F (d : ℕ) := finBitEncoding d
open MalTsevProjectedWitnessFilter
abbrev MalTsevProjectedWitnessFilter.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevProjectedWitnessFilter.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevProjectedWitnessFilter.Indices := listBitEncoding natBitEncoding
abbrev MalTsevProjectedWitnessFilter.Context (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevProjectedWitnessFilter.Entry (d : ℕ) :=
  prodBitEncoding (Context d) (Row d)
abbrev MalTsevProjectedWitnessFilter.Input (d : ℕ) :=
  prodBitEncoding (Context d) (Rows d)

/-- Pure specification of constraint filtering. -/
def malTsevFilterProjectedWitnesses {d : ℕ}
    (default : Fin d)
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (rows : List (List (Fin d))) :
    List (List (Fin d)) :=
  rows.filter fun row =>
    decide (malTsevProjectedKey default indices row ∈ allowed)

/-- Source-paid membership test on one retained context and full
candidate row. An absent key or empty allowed table returns false. -/
noncomputable def malTsevProjectedWitnessAllowedProgram
    (d : ℕ) (default : Fin d) :
    Program
      ((List ℕ × List (List (Fin d))) × List (Fin d))
      Bool (Entry d) boolBitEncoding := by
  let F := F d
  let R := Row d
  let Rs := Rows d
  let I := Indices
  let C := Context d
  let E := Entry d
  let context : Program _ (List ℕ × List (List (Fin d)))
      E C := projectFirst C R
  let row : Program _ (List (Fin d)) E R :=
    projectSecond C R
  let indices : Program _ (List ℕ) E I :=
    (projectFirst I Rs).comp context
  let allowed : Program _ (List (List (Fin d))) E Rs :=
    (projectSecond I Rs).comp context
  let key : Program _ (List (Fin d)) E R :=
    (gatherFramedList F default).comp
      (row.fanout indices)
  let first : Program _ ℕ E natBitEncoding :=
    (firstIndexFramedList R).comp (key.fanout allowed)
  let length : Program _ ℕ E natBitEncoding :=
    (lengthFramedList R).comp allowed
  exact lessThan.comp (first.fanout length)

/-- The program decides whether the projected key of the row lies in the allowed list. -/
@[simp] theorem malTsevProjectedWitnessAllowedProgram_run
    (d : ℕ) (default : Fin d)
    (indices : List ℕ) (allowed : List (List (Fin d)))
    (row : List (Fin d)) :
    (malTsevProjectedWitnessAllowedProgram d default).run
      ((indices, allowed), row) =
        decide (malTsevProjectedKey default indices row ∈
          allowed) := by
  simp [malTsevProjectedWitnessAllowedProgram,
    malTsevProjectedKey,
    List.idxOf_lt_length_iff]
  rfl

/-- Filter all full rows using the physical context and the source
paid one-row membership test. -/
noncomputable def malTsevFilterProjectedWitnessesProgram
    (d : ℕ) (default : Fin d) :
    Program
      ((List ℕ × List (List (Fin d))) ×
        List (List (Fin d)))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let C := Context d
  let R := Row d
  let E := Entry d
  let In := Input d
  let enriched : Program _
      (List ((List ℕ × List (List (Fin d))) ×
        List (Fin d))) In (listBitEncoding E) :=
    retainedWordRow (Program.identity E)
  let accepted : Program _
      (List ((List ℕ × List (List (Fin d))) ×
        List (Fin d))) In (listBitEncoding E) :=
    (filterFramedList
      (malTsevProjectedWitnessAllowedProgram d default)).comp
        enriched
  exact (mapFramedList (projectSecond C R)).comp
    accepted

/-- The program keeps the witness rows whose projected key lies in the allowed list. -/
@[simp] theorem malTsevFilterProjectedWitnessesProgram_run
    (d : ℕ) (default : Fin d)
    (indices : List ℕ) (allowed : List (List (Fin d)))
    (rows : List (List (Fin d))) :
    (malTsevFilterProjectedWitnessesProgram d default).run
      ((indices, allowed), rows) =
        malTsevFilterProjectedWitnesses default
          indices allowed rows := by
  have hproj : (projectSecond (Context d) (Row d)).run =
      (Prod.snd :
        ((List ℕ × List (List (Fin d))) × List (Fin d)) →
          List (Fin d)) := by
    funext entry
    rfl
  simp only [malTsevFilterProjectedWitnessesProgram,
    Program.comp_run, mapFramedList_run,
    filterFramedList_run, retainedWordRow_run, hproj,
    malTsevFilterProjectedWitnesses]
  simp only [Program.identity]
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp only [List.map_cons, List.filter_cons,
        decide_eq_true_eq]
      split <;> simp_all

/-- Every accepted full row came from the supplied candidate list. -/
theorem malTsevFilterProjectedWitnesses_subset
    {d : ℕ} (default : Fin d)
    (indices : List ℕ) (allowed rows : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈ malTsevFilterProjectedWitnesses
      default indices allowed rows) :
    row ∈ rows :=
  (List.mem_filter.mp hrow).1

/-- Filtering has exactly the expected projected-key intersection.
The theorem is valid even on malformed short rows and indices. -/
theorem mem_malTsevFilterProjectedWitnesses_key_iff
    {d : ℕ} (default : Fin d)
    (indices : List ℕ) (allowed rows : List (List (Fin d)))
    (key : List (Fin d)) :
    key ∈ (malTsevFilterProjectedWitnesses default
      indices allowed rows).map
        (malTsevProjectedKey default indices) ↔
      key ∈ rows.map (malTsevProjectedKey default indices) ∧
        key ∈ allowed := by
  constructor
  · intro hkey
    obtain ⟨row, hrow, hvalue⟩ := List.mem_map.mp hkey
    obtain ⟨hsource, haccepted⟩ :=
      List.mem_filter.mp hrow
    have hallowed : malTsevProjectedKey default indices row ∈
        allowed := of_decide_eq_true haccepted
    exact ⟨List.mem_map.mpr ⟨row, hsource, hvalue⟩,
      hvalue ▸ hallowed⟩
  · rintro ⟨hsource, hallowed⟩
    obtain ⟨row, hrow, hvalue⟩ := List.mem_map.mp hsource
    apply List.mem_map.mpr
    refine ⟨row, List.mem_filter.mpr ⟨hrow, ?_⟩,
      hvalue⟩
    exact decide_eq_true (hvalue ▸ hallowed)

end SymPlGH.Complexity.Structured
