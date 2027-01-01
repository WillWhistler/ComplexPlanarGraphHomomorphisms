module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentGroupStepProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge

/-!
# Source-paid selection of an actual adjacent-swap anchor

For an unhandled value at either affected level, the selected anchor
must be a complete row of the original frame, with the old coordinate
holding that value. This program scans the physical frame, checks the
exact optional cell, and returns its first matching row. It never
invents a semantic relation witness.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentAnchorProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentAnchorProgram (d : ℕ) := listBitEncoding (F_caiChenAdjacentAnchorProgram d)
abbrev Rows_caiChenAdjacentAnchorProgram (d : ℕ) := listBitEncoding (Row_caiChenAdjacentAnchorProgram d)
abbrev Key_caiChenAdjacentAnchorProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (F_caiChenAdjacentAnchorProgram d)
abbrev Input_caiChenAdjacentAnchorProgram (d : ℕ) :=
  prodBitEncoding (Key_caiChenAdjacentAnchorProgram d) (Rows_caiChenAdjacentAnchorProgram d)
abbrev Entry_caiChenAdjacentAnchorProgram (d : ℕ) :=
  prodBitEncoding (Key_caiChenAdjacentAnchorProgram d) (Row_caiChenAdjacentAnchorProgram d)
abbrev CaiChenAdjacentAnchorProgram.Optional (d : ℕ) :=
  optionBitEncoding (F_caiChenAdjacentAnchorProgram d)
open CaiChenAdjacentAnchorProgram

/-- Exact physical optional-cell equality for one indexed frame
row, including malformed short rows. -/
noncomputable def adjacentAnchorRowMatchesProgram
    (d : ℕ) :
    Program ((ℕ × Fin d) × List (Fin d)) Bool
      (Entry_caiChenAdjacentAnchorProgram d) boolBitEncoding := by
  let E := Entry_caiChenAdjacentAnchorProgram d
  let K := Key_caiChenAdjacentAnchorProgram d
  let R := Row_caiChenAdjacentAnchorProgram d
  let O := Optional d
  let key : Program _ (ℕ × Fin d) E K :=
    projectFirst K R
  let row : Program _ (List (Fin d)) E R :=
    projectSecond K R
  let index : Program _ ℕ E natBitEncoding :=
    (projectFirst natBitEncoding (F_caiChenAdjacentAnchorProgram d)).comp key
  let value : Program _ (Fin d) E (F_caiChenAdjacentAnchorProgram d) :=
    (projectSecond natBitEncoding (F_caiChenAdjacentAnchorProgram d)).comp key
  let cell : Program _ (Option (Fin d)) E O :=
    (selectOptionalFramedList (F_caiChenAdjacentAnchorProgram d)).comp
      (index.fanout row)
  let wanted : Program _ (Option (Fin d)) E O :=
    (ofFiniteDomain (F_caiChenAdjacentAnchorProgram d) O some).comp value
  exact (ofFiniteDomain
    (prodBitEncoding O O) boolBitEncoding
      (fun pair => decide (pair.1 = pair.2))).comp
        (cell.fanout wanted)

/-- The anchor test checks the row value at the index. -/
@[simp] theorem adjacentAnchorRowMatchesProgram_run
    (d index : ℕ) (value : Fin d)
    (row : List (Fin d)) :
    (adjacentAnchorRowMatchesProgram d).run
      ((index, value), row) =
        decide (row[index]? = some value) := by
  simp [adjacentAnchorRowMatchesProgram]

/-- First actual frame row with the requested exact cell, or none.
The query key and all candidate rows are physically encoded. -/
noncomputable def adjacentAnchorAtValueProgram
    (d : ℕ) :
    Program ((ℕ × Fin d) × List (List (Fin d)))
      (Option (List (Fin d)))
      (Input_caiChenAdjacentAnchorProgram d) (optionBitEncoding (Row_caiChenAdjacentAnchorProgram d)) := by
  let In := Input_caiChenAdjacentAnchorProgram d
  let K := Key_caiChenAdjacentAnchorProgram d
  let R := Row_caiChenAdjacentAnchorProgram d
  let Rs := Rows_caiChenAdjacentAnchorProgram d
  let E := Entry_caiChenAdjacentAnchorProgram d
  let key : Program _ (ℕ × Fin d) In K :=
    projectFirst K Rs
  let rows : Program _ (List (List (Fin d)))
      In Rs := projectSecond K Rs
  let paired : Program _
      (List ((ℕ × Fin d) × List (Fin d)))
      In (listBitEncoding E) :=
    retainedWordRow (Program.identity E) |>.comp
      (key.fanout rows)
  let accepted : Program _
      (List ((ℕ × Fin d) × List (Fin d)))
      In (listBitEncoding E) :=
    (filterFramedList
      (adjacentAnchorRowMatchesProgram d)).comp
        paired
  let matched : Program _
      (List (List (Fin d))) In Rs :=
    (mapFramedList
      (projectSecond K R)).comp accepted
  exact (selectOptionalFramedList R).comp
    ((constant In natBitEncoding 0).fanout matched)

/-- The anchor program finds a row with the given value at an index. -/
@[simp] theorem adjacentAnchorAtValueProgram_run
    (d index : ℕ) (value : Fin d)
    (rows : List (List (Fin d))) :
    (adjacentAnchorAtValueProgram d).run
      ((index, value), rows) =
        (rows.filter fun row =>
          decide (row[index]? = some value)).head? := by
  have hpaired :
      (((rows.map fun row =>
          ((index, value), row)).filter
            (adjacentAnchorRowMatchesProgram d).run).map
              Prod.snd) =
        rows.filter (fun row =>
          decide (row[index]? = some value)) := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
        simp only [List.map_cons, List.filter_cons,
          adjacentAnchorRowMatchesProgram_run]
        by_cases h : row[index]? = some value <;>
          simp [h, ih]
  simp only [adjacentAnchorAtValueProgram,
    Program.comp_run, Program.fanout_run,
    constant_run, retainedWordRow_run,
    filterFramedList_run, mapFramedList_run,
    selectOptionalFramedList_run,
    Program.identity_run, projectFirst_run,
    projectSecond_run]
  have hsecond : (projectSecond (Key_caiChenAdjacentAnchorProgram d) (Row_caiChenAdjacentAnchorProgram d)).run =
      (Prod.snd :
        ((ℕ × Fin d) × List (Fin d)) →
          List (Fin d)) := by
    funext entry
    rfl
  rw [hsecond, hpaired]
  simp only [List.head?_eq_getElem?]

/-- The source-paid filter/head selector has the same result as a
first-match scan. This form connects it to the bounded controller's
operational equation. -/
theorem adjacentAnchorAtValueProgram_run_find
    (d index : ℕ) (value : Fin d)
    (rows : List (List (Fin d))) :
    (adjacentAnchorAtValueProgram d).run
      ((index, value), rows) =
        rows.find? (fun row =>
          decide (row[index]? = some value)) := by
  rw [adjacentAnchorAtValueProgram_run]
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      rw [List.filter_cons, List.find?_cons]
      cases h : decide (row[index]? = some value) <;>
        simp [ih]

/-- A selected row is literally in the input frame and has the
requested cell. -/
theorem adjacentAnchorAtValueProgram_selected
    (d index : ℕ) (value : Fin d)
    (rows : List (List (Fin d)))
    (row : List (Fin d))
    (hselected :
      (adjacentAnchorAtValueProgram d).run
        ((index, value), rows) = some row) :
    row ∈ rows ∧ row[index]? = some value := by
  rw [adjacentAnchorAtValueProgram_run] at hselected
  have hmem : row ∈ rows.filter
      (fun candidate =>
        decide (candidate[index]? = some value)) :=
    List.mem_of_mem_head? (by
      simpa [Option.mem_def] using hselected)
  obtain ⟨hrow, hcell⟩ := List.mem_filter.mp hmem
  exact ⟨hrow, of_decide_eq_true hcell⟩

/-- The selector succeeds exactly when a physical frame row has the
requested cell, even if the rows are malformed. -/
theorem adjacentAnchorAtValueProgram_isSome_iff
    (d index : ℕ) (value : Fin d)
    (rows : List (List (Fin d))) :
    ((adjacentAnchorAtValueProgram d).run
      ((index, value), rows)).isSome = true ↔
        ∃ row ∈ rows, row[index]? = some value := by
  rw [adjacentAnchorAtValueProgram_run]
  constructor
  · intro hsome
    cases hfilter : rows.filter
        (fun row => decide
          (row[index]? = some value)) with
    | nil => simp [hfilter] at hsome
    | cons row rest =>
        have hmem : row ∈ rows.filter
            (fun candidate => decide
              (candidate[index]? = some value)) := by
          rw [hfilter]
          simp
        obtain ⟨hrow, hcell⟩ :=
          List.mem_filter.mp hmem
        exact ⟨row, hrow,
          of_decide_eq_true hcell⟩
  · rintro ⟨row, hrow, hcell⟩
    have hmem : row ∈ rows.filter
        (fun candidate => decide
          (candidate[index]? = some value)) :=
      List.mem_filter.mpr
        ⟨hrow, decide_eq_true hcell⟩
    have hne := List.ne_nil_of_mem hmem
    exact Option.isSome_iff_ne_none.mpr
      (fun hhead => hne
        (List.head?_eq_none_iff.mp hhead))

/-- A selected row decodes to an actual related source tuple with
the requested coordinate value. No semantic choice is made by the
program. -/
theorem adjacentAnchorAtValueProgram_sound_of_frame
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (index : Fin n) (value : Fin d)
    (row : List (Fin d))
    (hselected :
      (adjacentAnchorAtValueProgram d).run
        ((index.val, value), rows) = some row) :
    ∃ anchor : Fin n → Fin d,
      row = List.ofFn anchor ∧ relation anchor ∧
        anchor index = value := by
  obtain ⟨hrow, hcell⟩ :=
    adjacentAnchorAtValueProgram_selected
      d index.val value rows row hselected
  let anchor := malTsevRowTuple default n row
  have hencoded : List.ofFn anchor = row :=
    malTsevRowTuple_ofFn default row
      (hrows row hrow)
  have hrelation : relation anchor :=
    hframe.subset anchor (hencoded ▸ hrow)
  refine ⟨anchor, hencoded.symm, hrelation, ?_⟩
  simp [anchor, malTsevRowTuple, hcell]

/-- Every coordinate value observed in the relation has a selected
physical anchor in the supplied frame. -/
theorem adjacentAnchorAtValueProgram_exists_of_observed
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (index : Fin n) (value : Fin d)
    (target : Fin n → Fin d)
    (htarget : relation target)
    (hvalue : target index = value) :
    ∃ row : List (Fin d),
      (adjacentAnchorAtValueProgram d).run
        ((index.val, value), rows) = some row := by
  obtain ⟨witness, _, hwitness, _,
    hwitnessValue, _, _⟩ :=
    hframe.commonPrefix index target target
      htarget htarget (by intro _ _; rfl)
  have hphysical : ∃ row ∈ rows,
      row[index.val]? = some value := by
    exact ⟨List.ofFn witness, hwitness,
      by simp [hwitnessValue, hvalue]⟩
  have hsome :=
    (adjacentAnchorAtValueProgram_isSome_iff
      d index.val value rows).2 hphysical
  cases h : (adjacentAnchorAtValueProgram d).run
      ((index.val, value), rows) with
  | none => simp [h] at hsome
  | some row => exact ⟨row, rfl⟩

end SymPlGH.Problem.CaiChen
