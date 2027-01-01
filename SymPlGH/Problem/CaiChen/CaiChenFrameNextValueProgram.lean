module

public import SymPlGH.Problem.CaiChen.CaiChenTypeUnionProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Finite

/-!
# Source-paid next-value extraction from a pinned frame

After pinning a relation to a supported prefix, `ComputeType`
enumerates the possible next domain values. A common-prefix frame
contains a witness for every such coordinate value. This module
scans its physical rows at one input-supplied index and deduplicates
the values. The index and rows are explicit encoded resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev F_caiChenFrameNextValueProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenFrameNextValueProgram (d : ℕ) := listBitEncoding (F_caiChenFrameNextValueProgram d)
abbrev Rows_caiChenFrameNextValueProgram (d : ℕ) := listBitEncoding (Row_caiChenFrameNextValueProgram d)
abbrev Input_caiChenFrameNextValueProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (Rows_caiChenFrameNextValueProgram d)

/-- Read a chosen cell of one physical row, returning an empty or
singleton list so the surrounding framed-list host can flatten it. -/
noncomputable def nextValueEntryProgram (d : ℕ) :
    Program (ℕ × List (Fin d))
      (List (Fin d))
      (prodBitEncoding natBitEncoding (Row_caiChenFrameNextValueProgram d))
      (Row_caiChenFrameNextValueProgram d) :=
  (ofFiniteDomain (optionBitEncoding (F_caiChenFrameNextValueProgram d))
    (Row_caiChenFrameNextValueProgram d) Option.toList).comp
      (selectOptionalFramedList (F_caiChenFrameNextValueProgram d))

/-- The next value program reads the row entry at the index. -/
@[simp] theorem nextValueEntryProgram_run
    (d index : ℕ) (row : List (Fin d)) :
    (nextValueEntryProgram d).run
        (index, row) = row[index]?.toList := by
  simp [nextValueEntryProgram]

/-- Physical next-coordinate values occurring in a supplied frame,
with duplicates removed in first-occurrence order. -/
noncomputable def frameNextValuesProgram (d : ℕ) :
    Program (ℕ × List (List (Fin d)))
      (List (Fin d))
      (Input_caiChenFrameNextValueProgram d) (Row_caiChenFrameNextValueProgram d) :=
  (dedupFramedList (F_caiChenFrameNextValueProgram d)).comp
    ((flattenFramedList (F_caiChenFrameNextValueProgram d)).comp
      (retainedWordRow
        (nextValueEntryProgram d)))

/-- The machine's output contains exactly the values occurring at
the requested physical row index, including on malformed short rows. -/
theorem mem_frameNextValuesProgram_run
    (d index : ℕ)
    (rows : List (List (Fin d)))
    (value : Fin d) :
    value ∈ (frameNextValuesProgram d).run
        (index, rows) ↔
      ∃ row ∈ rows, row[index]? = some value := by
  simp only [frameNextValuesProgram,
    Program.comp_run, mem_dedupFramedList_run,
    flattenFramedList_run,
    retainedWordRow_run, List.mem_flatten,
    List.mem_map]
  constructor
  · rintro ⟨entry, ⟨row, hrow, rfl⟩,
      hvalue⟩
    refine ⟨row, hrow, ?_⟩
    rw [nextValueEntryProgram_run] at hvalue
    exact Option.mem_toList.mp hvalue
  · rintro ⟨row, hrow, hcell⟩
    refine ⟨[value], ?_, by simp⟩
    exact ⟨row, hrow, by
      simp [nextValueEntryProgram_run,
        hcell]⟩

/-- The physical scan of a complete common-prefix frame recovers
exactly the values possible at a coordinate of its relation. In
`ComputeType` the supplied frame is the one produced after pinning
the current prefix. -/
theorem frameNextValuesProgram_exact_of_typedFrame
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (index : Fin n) (value : Fin d) :
    value ∈ (frameNextValuesProgram d).run
        (index.val, frames.map List.ofFn) ↔
      ∃ tuple : Fin n → Fin d,
        relation tuple ∧ tuple index = value := by
  rw [mem_frameNextValuesProgram_run]
  constructor
  · rintro ⟨row, hrow, hcell⟩
    obtain ⟨tuple, htuple, rfl⟩ :=
      List.mem_map.mp hrow
    refine ⟨tuple, hframe.subset tuple htuple, ?_⟩
    simpa using hcell
  · rintro ⟨tuple, htuple, hvalue⟩
    obtain ⟨witnessFirst, witnessSecond,
      hfirst, hsecond, hfirstValue,
      hsecondValue, hshared⟩ :=
      hframe.commonPrefix index tuple tuple
        htuple htuple (by intro _ _; rfl)
    refine ⟨List.ofFn witnessFirst,
      List.mem_map.mpr
        ⟨witnessFirst, hfirst, rfl⟩, ?_⟩
    simp [hfirstValue, hvalue]

/-- Raw physical rows have the same exact next-value property once
their declared arity and frame invariant are certified. -/
theorem frameNextValuesProgram_exact_of_rawFrame
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (index : Fin n) (value : Fin d) :
    value ∈ (frameNextValuesProgram d).run
        (index.val, rows) ↔
      ∃ tuple : Fin n → Fin d,
        relation tuple ∧ tuple index = value := by
  have htyped := malTsevFrame_typedRows default
    relation rows hrows hframe
  have h := frameNextValuesProgram_exact_of_typedFrame
    relation (malTsevTypedRows default n rows)
      htyped index value
  simpa only [malTsevTypedRows_map_ofFn default
    rows hrows] using h

end SymPlGH.Problem.CaiChen
