module

public import SymPlGH.Complexity.Structured.MalTsevOneRoundPinProgram
public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessRounds
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid availability witnesses for a first-coordinate pin

For each coordinate supplied by the physical marker list, project
the frame onto the pair (0,i), saturate this fixed two-coordinate
key space with full witnesses, and retain rows satisfying the
requested first-coordinate pin. The result is a physical row list;
semantic completeness uses the projected-closure theorem separately.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFirstPinAvailableProgram.F (d : ℕ) := finBitEncoding d
open MalTsevFirstPinAvailableProgram
abbrev MalTsevFirstPinAvailableProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevFirstPinAvailableProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevFirstPinAvailableProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevFirstPinAvailableProgram.IndexedMarker :=
  prodBitEncoding natBitEncoding unitBitEncoding
abbrev MalTsevFirstPinAvailableProgram.Entry (d : ℕ) :=
  prodBitEncoding (Rows d) IndexedMarker
abbrev MalTsevFirstPinAvailableProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevFirstPinAvailableProgram.Input (d : ℕ) :=
  prodBitEncoding (Rows d) Markers

/-- Semantic specification of the physically printed availability
rows. The projection arity is always two, including at i=0. -/
noncomputable def malTsevFirstPinAvailableRows {d : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d)
    (frames : List (List (Fin d)))
    (markers : List Unit) : List (List (Fin d)) :=
  ((markers.mapIdx fun index marker => (index, marker)).map fun entry =>
    malTsevFilterProjectedWitnesses default [0] [[value]]
      ((malTsevProjectedWitnessBoundedProgram d 2 default operation).run
        ([0, entry.1], frames))).flatten

/-- One marker-indexed entry runs the fixed two-coordinate closure,
then filters by the pin value. -/
noncomputable def malTsevFirstPinAvailableAtProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d) :
    Program
      (List (List (Fin d)) × (ℕ × Unit))
      (List (List (Fin d)))
      (Entry d) (Rows d) := by
  let R := Row d
  let Rs := Rows d
  let E := Entry d
  let I := Indices
  let frames : Program _ (List (List (Fin d))) E Rs :=
    projectFirst Rs IndexedMarker
  let index : Program _ ℕ E natBitEncoding :=
    (projectFirst natBitEncoding unitBitEncoding).comp
      (projectSecond Rs IndexedMarker)
  let zero : Program _ ℕ E natBitEncoding :=
    constant E natBitEncoding 0
  let pairIndices : Program _ (List ℕ) E I :=
    (appendFramedList natBitEncoding).comp
      (((singletonFramedList natBitEncoding).comp zero).fanout
        ((singletonFramedList natBitEncoding).comp index))
  let saturated : Program _ (List (List (Fin d))) E Rs :=
    (malTsevProjectedWitnessBoundedProgram d 2 default operation).comp
      (pairIndices.fanout frames)
  let context : Program _
      (List ℕ × List (List (Fin d))) E
      (prodBitEncoding I Rs) :=
    constant E (prodBitEncoding I Rs) ([0], [[value]])
  exact (malTsevFilterProjectedWitnessesProgram d default).comp
    (context.fanout saturated)

/-- At a coordinate, the program keeps the bounded witnesses on `(0, i)` whose first coordinate is
    the pinned value. -/
@[simp] theorem malTsevFirstPinAvailableAtProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d)
    (frames : List (List (Fin d)))
    (index : ℕ) (marker : Unit) :
    (malTsevFirstPinAvailableAtProgram d default
      operation value).run (frames, (index, marker)) =
      malTsevFilterProjectedWitnesses default [0] [[value]]
        ((malTsevProjectedWitnessBoundedProgram d 2 default
          operation).run ([0, index], frames)) := by
  simp [malTsevFirstPinAvailableAtProgram]

/-- The physical marker list pays for each coordinate-specific
closure call and the final concatenation. -/
noncomputable def malTsevFirstPinAvailableProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d) :
    Program
      (List (List (Fin d)) × List Unit)
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let Rs := Rows d
  let E := Entry d
  let In := Input d
  let frames : Program _ (List (List (Fin d))) In Rs :=
    projectFirst Rs Markers
  let markers : Program _ (List Unit) In Markers :=
    projectSecond Rs Markers
  let indexed : Program _ (List (ℕ × Unit)) In
      (listBitEncoding IndexedMarker) :=
    (enumerateFramedList unitBitEncoding).comp markers
  let blocks : Program _
      (List (List (List (Fin d)))) In
      (listBitEncoding Rs) :=
    (retainedWordRow
      (malTsevFirstPinAvailableAtProgram d default
        operation value)).comp (frames.fanout indexed)
  exact (flattenFramedList (Row d)).comp blocks

/-- The program computes the first-pin availability rows. -/
@[simp] theorem malTsevFirstPinAvailableProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (value : Fin d)
    (frames : List (List (Fin d)))
    (markers : List Unit) :
    (malTsevFirstPinAvailableProgram d default
      operation value).run (frames, markers) =
        malTsevFirstPinAvailableRows default operation value
          frames markers := by
  simp [malTsevFirstPinAvailableProgram,
    malTsevFirstPinAvailableRows]
  congr 1
  apply List.map_congr_left
  intro ⟨index, marker⟩ _
  simp

end SymPlGH.Complexity.Structured
