module

public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid one-round first-pin candidate printer

The caller supplies full rows from an input frame and the
two-coordinate availability witnesses. A physical marker list pays
for the full projection indices. The program appends the two row
lists, runs one complete ternary round, and keeps precisely the rows
with the requested first-coordinate value.

The separate semantic theorem
`Core.firstPinRoundFrame_isFrame` supplies correctness when the
availability witnesses cover all pinned coordinate values.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevOneRoundPinProgram.F (d : ℕ) := finBitEncoding d
open MalTsevOneRoundPinProgram
abbrev MalTsevOneRoundPinProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevOneRoundPinProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevOneRoundPinProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevOneRoundPinProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevOneRoundPinProgram.Input (d : ℕ) :=
  prodBitEncoding Markers (prodBitEncoding (Rows d) (Rows d))

/-- Zero-based coordinate indices generated from physical markers. -/
def malTsevMarkerIndices (markers : List Unit) : List ℕ :=
  (markers.mapIdx fun index marker => (index, marker)).map Prod.fst

/-- The marker indices are `0, …, n - 1` for `n` markers. -/
theorem malTsevMarkerIndices_eq_range
    (markers : List Unit) :
    malTsevMarkerIndices markers = List.range markers.length := by
  apply List.ext_getElem
  · simp [malTsevMarkerIndices]
  · intro index hleft hright
    simp [malTsevMarkerIndices]

/-- Projecting a row onto all marker indices returns the row. -/
theorem malTsevProjectedKey_markerIndices
    {d : ℕ} (default : Fin d)
    (markers : List Unit) (row : List (Fin d))
    (hlen : row.length = markers.length) :
    malTsevProjectedKey default
      (malTsevMarkerIndices markers) row = row := by
  rw [malTsevMarkerIndices_eq_range]
  apply List.ext_getElem
  · simp [malTsevProjectedKey, hlen]
  · intro index hleft hright
    have hindex : index < row.length := hright
    simp [malTsevProjectedKey,
      List.getElem?_eq_getElem hindex]

/-- Exact semantic specification of the one-round pin printer. -/
noncomputable def malTsevOneRoundPinRows {d : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d) (markers : List Unit)
    (frames available : List (List (Fin d))) :
    List (List (Fin d)) :=
  malTsevFilterProjectedWitnesses default [0] [[value]]
    (malTsevProjectedWitnessRound default operation
      (malTsevMarkerIndices markers) (frames ++ available))

/-- The standard-TM2 program pays for every generated index, row,
triple, and membership test from physically framed input. -/
noncomputable def malTsevOneRoundPinProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d) :
    Program
      (List Unit ×
        (List (List (Fin d)) × List (List (Fin d))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let M := Markers
  let I := Indices
  let R := Row d
  let Rs := Rows d
  let In := Input d
  let markerList : Program _ (List Unit) In M :=
    projectFirst M (prodBitEncoding Rs Rs)
  let frameAndAvailable : Program _
      (List (List (Fin d)) × List (List (Fin d)))
      In (prodBitEncoding Rs Rs) :=
    projectSecond M (prodBitEncoding Rs Rs)
  let seed : Program _ (List (List (Fin d))) In Rs :=
    (appendFramedList R).comp frameAndAvailable
  let indices : Program _ (List ℕ) In I :=
    ((mapFramedList
      (projectFirst natBitEncoding unitBitEncoding)).comp
        (enumerateFramedList unitBitEncoding)).comp
          markerList
  let round : Program _ (List (List (Fin d))) In Rs :=
    (malTsevProjectedWitnessRoundProgram d default operation).comp
      (indices.fanout seed)
  let context : Program _
      (List ℕ × List (List (Fin d))) In
      (prodBitEncoding I Rs) :=
    constant In (prodBitEncoding I Rs) ([0], [[value]])
  exact (malTsevFilterProjectedWitnessesProgram d default).comp
    (context.fanout round)

/-- The program computes one first-pin round. -/
@[simp] theorem malTsevOneRoundPinProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d) (markers : List Unit)
    (frames available : List (List (Fin d))) :
    (malTsevOneRoundPinProgram d default operation value).run
      (markers, (frames, available)) =
        malTsevOneRoundPinRows default operation value
          markers frames available := by
  have hproj :
      (projectFirst natBitEncoding unitBitEncoding).run =
        (Prod.fst : (ℕ × Unit) → ℕ) := by
    funext pair
    rfl
  simp [malTsevOneRoundPinProgram,
    malTsevOneRoundPinRows, malTsevMarkerIndices, hproj]

end SymPlGH.Complexity.Structured
