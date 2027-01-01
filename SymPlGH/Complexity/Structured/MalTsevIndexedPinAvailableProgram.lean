module

public import SymPlGH.Complexity.Structured.MalTsevFirstPinAvailableProgram

/-!
# Source-paid availability witnesses for an indexed pin

The pin coordinate and value are physically supplied, so this
program can be used inside a prefix fold. For each marker-indexed
coordinate i, it saturates the two-coordinate projection [k,i]
while retaining full assignment witnesses, then filters by x_k=a.
The program has an exact run on malformed inputs as well.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevIndexedPinAvailableProgram.F (d : ℕ) := finBitEncoding d
open MalTsevIndexedPinAvailableProgram
abbrev MalTsevIndexedPinAvailableProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevIndexedPinAvailableProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevIndexedPinAvailableProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevIndexedPinAvailableProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevIndexedPinAvailableProgram.Pin (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)
abbrev MalTsevIndexedPinAvailableProgram.IndexedMarker :=
  prodBitEncoding natBitEncoding unitBitEncoding
abbrev MalTsevIndexedPinAvailableProgram.Context (d : ℕ) :=
  prodBitEncoding (Pin d) (Rows d)
abbrev MalTsevIndexedPinAvailableProgram.Entry (d : ℕ) :=
  prodBitEncoding (Context d) IndexedMarker
abbrev MalTsevIndexedPinAvailableProgram.Input (d : ℕ) :=
  prodBitEncoding (Pin d)
    (prodBitEncoding Markers (Rows d))

/-- The available rows witnessing the pin of an index to a value. -/
noncomputable def malTsevIndexedPinAvailableRows
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (frames : List (List (Fin d)))
    (markers : List Unit) :
    List (List (Fin d)) :=
  ((markers.mapIdx fun index marker => (index, marker)).map
    fun entry =>
      malTsevFilterProjectedWitnesses default
        [pinIndex] [[value]]
        ((malTsevProjectedWitnessBoundedProgram d 2
          default operation).run
            ([pinIndex, entry.1], frames))).flatten

/-- The program printing the available rows for an indexed pin. -/
noncomputable def malTsevIndexedPinAvailableAtProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((ℕ × Fin d) × List (List (Fin d))) ×
        (ℕ × Unit))
      (List (List (Fin d)))
      (Entry d) (Rows d) := by
  let R := Row d
  let Rs := Rows d
  let I := Indices
  let E := Entry d
  let C := Context d
  let P := Pin d
  let context : Program _ ((ℕ × Fin d) ×
      List (List (Fin d))) E C :=
    projectFirst C IndexedMarker
  let pin : Program _ (ℕ × Fin d) E P :=
    (projectFirst P Rs).comp context
  let pinIndex : Program _ ℕ E natBitEncoding :=
    (projectFirst natBitEncoding (F d)).comp pin
  let value : Program _ (Fin d) E (F d) :=
    (projectSecond natBitEncoding (F d)).comp pin
  let frames : Program _ (List (List (Fin d))) E Rs :=
    (projectSecond P Rs).comp context
  let coordinate : Program _ ℕ E natBitEncoding :=
    (projectFirst natBitEncoding unitBitEncoding).comp
      (projectSecond C IndexedMarker)
  let pinIndexList : Program _ (List ℕ) E I :=
    (singletonFramedList natBitEncoding).comp
      pinIndex
  let projection : Program _ (List ℕ) E I :=
    (appendFramedList natBitEncoding).comp
      (pinIndexList.fanout
        ((singletonFramedList natBitEncoding).comp
          coordinate))
  let saturated : Program _ (List (List (Fin d))) E Rs :=
    (malTsevProjectedWitnessBoundedProgram d 2
      default operation).comp
        (projection.fanout frames)
  let allowed : Program _ (List (List (Fin d))) E Rs :=
    ((singletonFramedList R).comp
      ((singletonFramedList (F d)).comp value))
  let filterContext : Program _
      (List ℕ × List (List (Fin d))) E
      (prodBitEncoding I Rs) :=
    pinIndexList.fanout allowed
  exact (malTsevFilterProjectedWitnessesProgram d
    default).comp (filterContext.fanout saturated)

/-- At a coordinate, the program keeps the bounded witnesses on `(pin, i)` whose pin coordinate is
    the pinned value. -/
@[simp] theorem malTsevIndexedPinAvailableAtProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (frames : List (List (Fin d)))
    (coordinate : ℕ) (marker : Unit) :
    (malTsevIndexedPinAvailableAtProgram d default
      operation).run
        (((pinIndex, value), frames),
          (coordinate, marker)) =
      malTsevFilterProjectedWitnesses default
        [pinIndex] [[value]]
        ((malTsevProjectedWitnessBoundedProgram d 2
          default operation).run
            ([pinIndex, coordinate], frames)) := by
  simp [malTsevIndexedPinAvailableAtProgram]

/-- The polynomial-time program sending `((pinIndex, value), (markers, frames))` to
    `malTsevIndexedPinAvailableRows default operation pinIndex value frames markers`. -/
noncomputable def malTsevIndexedPinAvailableProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((ℕ × Fin d) ×
        (List Unit × List (List (Fin d))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let P := Pin d
  let M := Markers
  let Rs := Rows d
  let In := Input d
  let pin : Program _ (ℕ × Fin d) In P :=
    projectFirst P (prodBitEncoding M Rs)
  let payload : Program _
      (List Unit × List (List (Fin d)))
      In (prodBitEncoding M Rs) :=
    projectSecond P (prodBitEncoding M Rs)
  let markers : Program _ (List Unit) In M :=
    (projectFirst M Rs).comp payload
  let frames : Program _ (List (List (Fin d))) In Rs :=
    (projectSecond M Rs).comp payload
  let context : Program _
      ((ℕ × Fin d) × List (List (Fin d)))
      In (Context d) :=
    pin.fanout frames
  let indexed : Program _ (List (ℕ × Unit)) In
      (listBitEncoding IndexedMarker) :=
    (enumerateFramedList unitBitEncoding).comp
      markers
  let blocks : Program _
      (List (List (List (Fin d)))) In
      (listBitEncoding Rs) :=
    (retainedWordRow
      (malTsevIndexedPinAvailableAtProgram d default
        operation)).comp (context.fanout indexed)
  exact (flattenFramedList (Row d)).comp blocks

/-- The program computes the indexed-pin availability rows. -/
@[simp] theorem malTsevIndexedPinAvailableProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (frames : List (List (Fin d))) :
    (malTsevIndexedPinAvailableProgram d default
      operation).run
        ((pinIndex, value), (markers, frames)) =
      malTsevIndexedPinAvailableRows default
        operation pinIndex value frames markers := by
  simp [malTsevIndexedPinAvailableProgram,
    malTsevIndexedPinAvailableRows]
  congr 1
  apply List.map_congr_left
  intro ⟨coordinate, marker⟩ _
  simp

end SymPlGH.Complexity.Structured
