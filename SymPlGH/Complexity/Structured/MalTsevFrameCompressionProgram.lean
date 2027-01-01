module

public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid small-frame compression

The deterministic frame normalizer already prints one short row
for each coordinate and domain value. This program retains only
rows whose length matches the physically framed variable-marker
list. For positive arity, absent queries print the empty row and
are discarded; present queries print full related witnesses.
The retained list has at most n*d rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFrameCompressionProgram.F (d : ℕ) := finBitEncoding d
open MalTsevFrameCompressionProgram
abbrev MalTsevFrameCompressionProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevFrameCompressionProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevFrameCompressionProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevFrameCompressionProgram.Key (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)
abbrev MalTsevFrameCompressionProgram.Keys (d : ℕ) := listBitEncoding (Key d)
abbrev MalTsevFrameCompressionProgram.Table (d : ℕ) :=
  prodBitEncoding (prodBitEncoding (Keys d) (Rows d))
    (optionBitEncoding (Row d))
abbrev MalTsevFrameCompressionProgram.Input (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevFrameCompressionProgram.Entry (d : ℕ) :=
  prodBitEncoding Markers (Row d)

/-- The rows of the compressed small frame. -/
def malTsevCompressedFrameRows (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    List (List (Fin d)) :=
  ((malTsevFrameNormalizedShortTable d operation
    markers frames).1.2).filter
      (fun row => decide (row.length = markers.length))

/-- The polynomial-time program sending `(markers, row)` to `decide (row.length = markers.length)`. -/
noncomputable def malTsevFullLengthRowProgram
    (d : ℕ) :
    Program
      (List Unit × List (Fin d)) Bool
      (Entry d) boolBitEncoding := by
  let M := Markers
  let R := Row d
  let E := Entry d
  let markers : Program _ (List Unit) E M :=
    projectFirst M R
  let row : Program _ (List (Fin d)) E R :=
    projectSecond M R
  let markerLength : Program _ ℕ E natBitEncoding :=
    (lengthFramedList unitBitEncoding).comp markers
  let rowLength : Program _ ℕ E natBitEncoding :=
    (lengthFramedList (F d)).comp row
  exact equal.comp (rowLength.fanout markerLength)

/-- The program decides whether the row has one entry per marker. -/
@[simp] theorem malTsevFullLengthRowProgram_run
    (d : ℕ)
    (markers : List Unit) (row : List (Fin d)) :
    (malTsevFullLengthRowProgram d).run
      (markers, row) =
        decide (row.length = markers.length) := by
  simp [malTsevFullLengthRowProgram]

/-- Source-paid short-table printer followed by a physical
length filter and removal of the retained marker context. -/
noncomputable def malTsevCompressedFrameProgram
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List Unit × List (List (Fin d)))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let M := Markers
  let R := Row d
  let Rs := Rows d
  let In := Input d
  let E := Entry d
  let markers : Program _ (List Unit) In M :=
    projectFirst M Rs
  let table : Program _
      ((List (ℕ × Fin d) × List (List (Fin d))) ×
        Option (List (Fin d))) In (Table d) :=
    malTsevFrameNormalizedShortTableProgram d operation
  let rows : Program _ (List (List (Fin d))) In Rs :=
    (projectSecond (Keys d) Rs).comp
      ((projectFirst (prodBitEncoding (Keys d) Rs)
        (optionBitEncoding R)).comp table)
  let contextual : Program _
      (List (List Unit × List (Fin d))) In
      (listBitEncoding E) :=
    (retainedWordRow (Program.identity E)).comp
      (markers.fanout rows)
  let kept : Program _
      (List (List Unit × List (Fin d))) In
      (listBitEncoding E) :=
    (filterFramedList (malTsevFullLengthRowProgram d)).comp
      contextual
  exact (mapFramedList (projectSecond M R)).comp kept

/-- The program computes the compressed frame rows. -/
@[simp] theorem malTsevCompressedFrameProgram_run
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    (malTsevCompressedFrameProgram d operation).run
      (markers, frames) =
        malTsevCompressedFrameRows d operation
          markers frames := by
  have hproj :
      (projectSecond Markers (Row d)).run =
        (Prod.snd :
          (List Unit × List (Fin d)) →
            List (Fin d)) := by
    funext pair
    rfl
  simp [malTsevCompressedFrameProgram,
    malTsevCompressedFrameRows, hproj]
  induction (malTsevFrameNormalizedShortTable d operation
    markers frames).1.2 with
  | nil => rfl
  | cons row rows ih =>
      simp only [List.filter_cons, List.map_cons,
        malTsevFullLengthRowProgram_run]
      by_cases h : row.length = markers.length
      · simp [h, ih]
      · simp [h, ih]

/-- The compressed frame has at most `n * d` rows, where `n` is the number of markers. -/
theorem malTsevCompressedFrameRows_card_le
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    (malTsevCompressedFrameRows d operation
      markers frames).length ≤ markers.length * d := by
  calc
    _ ≤ (malTsevFrameNormalizedShortTable d operation
        markers frames).1.2.length :=
      List.length_filter_le _ _
    _ = markers.length * d :=
      malTsevFrameNormalizedShortTable_rowCount d
        operation markers frames

/-- Every compressed frame row has length the number of markers. -/
theorem malTsevCompressedFrameRows_row_length
    (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈ malTsevCompressedFrameRows
      d operation markers frames) :
    row.length = markers.length := by
  exact of_decide_eq_true
    (List.mem_filter.mp hrow).2

end SymPlGH.Complexity.Structured
