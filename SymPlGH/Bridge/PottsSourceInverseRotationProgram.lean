module

public import SymPlGH.Bridge.PottsBitizedSourceTablesProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid inverse rotation table

The ordered port rows need the successor in the chosen row order,
which is the inverse of the public map rotation. Each inverse entry is
the first index where the original permutation table takes that dart
value. A physically enumerated retained row computes all entries and
the public parser pays for the complete source table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_pottsSourceInverseRotationProgram := natBitEncoding
abbrev NL_pottsSourceInverseRotationProgram := listBitEncoding N_pottsSourceInverseRotationProgram
abbrev PottsSourceInverseRotationProgram.NN := prodBitEncoding N_pottsSourceInverseRotationProgram N_pottsSourceInverseRotationProgram
open PottsSourceInverseRotationProgram

/-- Locate one dart in the complete rotation-successor list. -/
noncomputable def numericIndexedInverseRotation :
    Program (List ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding NL_pottsSourceInverseRotationProgram NN) N_pottsSourceInverseRotationProgram := by
  let table : Program _ _ _ NL_pottsSourceInverseRotationProgram := projectFirst NL_pottsSourceInverseRotationProgram NN
  let indexed : Program _ _ _ NN := projectSecond NL_pottsSourceInverseRotationProgram NN
  let dart : Program _ _ _ N_pottsSourceInverseRotationProgram := (projectFirst N_pottsSourceInverseRotationProgram N_pottsSourceInverseRotationProgram).comp indexed
  exact (firstIndexFramedList N_pottsSourceInverseRotationProgram).comp (dart.fanout table)

/-- The inverse rotation of a dart is its index in the rotation table. -/
@[simp] theorem numericIndexedInverseRotation_run
    (table : List ℕ) (dart value : ℕ) :
    numericIndexedInverseRotation.run (table, (dart, value)) =
      table.idxOf dart :=
  rfl

/-- Compute the full inverse table by scans paid for by the physical
rotation table's own number of entries. -/
noncomputable def numericInverseRotationTable :
    Program (List ℕ) (List ℕ) NL_pottsSourceInverseRotationProgram NL_pottsSourceInverseRotationProgram := by
  exact (retainedWordRow numericIndexedInverseRotation).comp
    ((Program.identity NL_pottsSourceInverseRotationProgram).fanout (enumerateFramedList N_pottsSourceInverseRotationProgram))

/-- The inverse rotation program computes the inverse of a rotation table. -/
theorem numericInverseRotationTable_run (table : List ℕ) :
    numericInverseRotationTable.run table =
      table.mapIdx fun dart _ => table.idxOf dart := by
  simp only [numericInverseRotationTable, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- Complete physical source-word to inverse-rotation-table program. -/
noncomputable def pottsSourceInverseRotationProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL_pottsSourceInverseRotationProgram :=
  numericInverseRotationTable.comp
    ((projectFirst NL_pottsSourceInverseRotationProgram NL_pottsSourceInverseRotationProgram).comp pottsBitizedSourceTablesProgram)

end SymPlGH.Bridge
