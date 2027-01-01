module

public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalTableRepresentation
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.Option

/-!
# Source-paid writer for supplied optional witness-query frames

One physical unit marker pays for each coordinate. The fixed finite
domain supplies the second coordinate of every key. A separate framed
option row, aligned in row-major order on canonical inputs, pays for
each present witness tuple. This writer does not construct the
optional queries themselves.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevWitnessPhysicalShortRowsProgram.Value (d : ℕ) := finBitEncoding d
open MalTsevWitnessPhysicalShortRowsProgram
abbrev MalTsevWitnessPhysicalShortRowsProgram.Row (d : ℕ) := listBitEncoding (Value d)
abbrev MalTsevWitnessPhysicalShortRowsProgram.OptionalRow (d : ℕ) := optionBitEncoding (Row d)
abbrev MalTsevWitnessPhysicalShortRowsProgram.Key (d : ℕ) :=
  prodBitEncoding natBitEncoding (Value d)
abbrev MalTsevWitnessPhysicalShortRowsProgram.Keys (d : ℕ) := listBitEncoding (Key d)
abbrev MalTsevWitnessPhysicalShortRowsProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevWitnessPhysicalShortRowsProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevWitnessPhysicalShortRowsProgram.OptionalRows (d : ℕ) :=
  listBitEncoding (OptionalRow d)

/-- Print every typed coordinate/value key in row-major order from
one physical marker per coordinate. The finite domain list is fixed
when this program is built. -/
noncomputable def malTsevWitnessPhysicalKeysProgram (d : ℕ) :
    Program (List Unit) (List (ℕ × Fin d))
      Markers (Keys d) := by
  let indices : Program (List Unit) (List ℕ)
      Markers (listBitEncoding natBitEncoding) :=
    (mapFramedList
      (projectFirst natBitEncoding unitBitEncoding)).comp
        (enumerateFramedList unitBitEncoding)
  let values : Program (List Unit) (List (Fin d))
      Markers (listBitEncoding (Value d)) :=
    constant Markers (listBitEncoding (Value d))
      (List.finRange d)
  exact (cartesianFramedList natBitEncoding (Value d)).comp
    (indices.fanout values)

/-- The program lists all witness keys (coordinate, value) for the given number of markers. -/
@[simp] theorem malTsevWitnessPhysicalKeysProgram_run
    (d : ℕ) (markers : List Unit) :
    (malTsevWitnessPhysicalKeysProgram d).run markers =
      allMalTsevWitnessKeys markers.length d := by
  simp [malTsevWitnessPhysicalKeysProgram,
    allMalTsevWitnessKeys, List.mapIdx_eq_ofFn,
    List.ofFn_eq_map, List.flatMap_def, Function.comp_def]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

/-- A physical optional-row frame prints its present row literally.
An absent row prints `[]`, which the query guard rejects at every
typed key. -/
noncomputable def malTsevWitnessPhysicalShortRowsProgram (d : ℕ) :
    Program (List (Option (List (Fin d))))
      (List (List (Fin d)))
      (OptionalRows d) (Rows d) :=
  mapFramedList (optionGetD (Row d) [])

/-- The program replaces every absent frame by the empty row. -/
@[simp] theorem malTsevWitnessPhysicalShortRowsProgram_run
    (d : ℕ) (frames : List (Option (List (Fin d)))) :
    (malTsevWitnessPhysicalShortRowsProgram d).run frames =
      frames.map (·.getD []) := by
  simp [malTsevWitnessPhysicalShortRowsProgram]

/-- One standard-TM2 structured program prints the complete physical
parallel keys and rows. Its input is two complete framed lists; its
polynomial-time and polynomial-output witnesses are carried by
`Program`, including on malformed unequal-length inputs. -/
noncomputable def malTsevWitnessPhysicalShortTableProgram (d : ℕ) :
    Program
      (List Unit × List (Option (List (Fin d))))
      (List (ℕ × Fin d) × List (List (Fin d)))
      (prodBitEncoding Markers (OptionalRows d))
      (prodBitEncoding (Keys d) (Rows d)) :=
  (malTsevWitnessPhysicalKeysProgram d).parallel
    (malTsevWitnessPhysicalShortRowsProgram d)

/-- The program prints all witness keys together with the short rows. -/
@[simp] theorem malTsevWitnessPhysicalShortTableProgram_run
    (d : ℕ) (markers : List Unit)
    (frames : List (Option (List (Fin d)))) :
    (malTsevWitnessPhysicalShortTableProgram d).run
      (markers, frames) =
        (allMalTsevWitnessKeys markers.length d,
          frames.map (·.getD [])) := by
  simp [malTsevWitnessPhysicalShortTableProgram]

end SymPlGH.Complexity.Structured
