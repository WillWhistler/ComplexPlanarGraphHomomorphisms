module

public import SymPlGH.Bridge.MarkerLeafNumericTables
public import SymPlGH.Problem.Planar.PlanarPottsPendantFieldsProgram

/-!
# Costed numeric tables for an isolated marker edge

The marker surgery may add an edge as a separate planar component when a
source variable has no occurrence. This source-paid program appends that
edge to the same pair of numeric tables used by the pendant writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.Potts

abbrev N_markerLeafIsolatedTablesProgram := natBitEncoding
abbrev NL_markerLeafIsolatedTablesProgram := listBitEncoding N_markerLeafIsolatedTablesProgram
abbrev Rows_markerLeafIsolatedTablesProgram := prodBitEncoding NL_markerLeafIsolatedTablesProgram NL_markerLeafIsolatedTablesProgram

noncomputable def rotationField_markerLeafIsolatedTablesProgram :
    Program (List ℕ × List ℕ) (List ℕ) Rows_markerLeafIsolatedTablesProgram NL_markerLeafIsolatedTablesProgram :=
  projectFirst NL_markerLeafIsolatedTablesProgram NL_markerLeafIsolatedTablesProgram

noncomputable def pairingField_markerLeafIsolatedTablesProgram :
    Program (List ℕ × List ℕ) (List ℕ) Rows_markerLeafIsolatedTablesProgram NL_markerLeafIsolatedTablesProgram :=
  projectSecond NL_markerLeafIsolatedTablesProgram NL_markerLeafIsolatedTablesProgram

noncomputable def MarkerLeafIsolatedTablesProgram.oldCount :
    Program (List ℕ × List ℕ) ℕ Rows_markerLeafIsolatedTablesProgram N_markerLeafIsolatedTablesProgram :=
  (lengthFramedList N_markerLeafIsolatedTablesProgram).comp rotationField_markerLeafIsolatedTablesProgram
open MarkerLeafIsolatedTablesProgram

noncomputable def nextCount :
    Program (List ℕ × List ℕ) ℕ Rows_markerLeafIsolatedTablesProgram N_markerLeafIsolatedTablesProgram :=
  successor.comp oldCount

noncomputable def rotationSuffix :
    Program (List ℕ × List ℕ) (List ℕ) Rows_markerLeafIsolatedTablesProgram NL_markerLeafIsolatedTablesProgram :=
  twoNaturalEntries.comp (oldCount.fanout nextCount)

noncomputable def pairingSuffix :
    Program (List ℕ × List ℕ) (List ℕ) Rows_markerLeafIsolatedTablesProgram NL_markerLeafIsolatedTablesProgram :=
  twoNaturalEntries.comp (nextCount.fanout oldCount)

/-- Append one separate marker edge with two singleton rotation vertices. -/
noncomputable def isolatedMarkerTablesProgram :
    Program (List ℕ × List ℕ) (List ℕ × List ℕ) Rows_markerLeafIsolatedTablesProgram Rows_markerLeafIsolatedTablesProgram :=
  ((appendFramedList N_markerLeafIsolatedTablesProgram).comp
      (rotationField_markerLeafIsolatedTablesProgram.fanout rotationSuffix)).fanout
    ((appendFramedList N_markerLeafIsolatedTablesProgram).comp
      (pairingField_markerLeafIsolatedTablesProgram.fanout pairingSuffix))

/-- The physical writer has the exact numeric table semantics. -/
@[simp] theorem isolatedMarkerTablesProgram_run
    (tables : List ℕ × List ℕ) :
    isolatedMarkerTablesProgram.run tables =
      (tables.1 ++ [tables.1.length, tables.1.length + 1],
       tables.2 ++ [tables.1.length + 1, tables.1.length]) := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

end SymPlGH.Bridge
