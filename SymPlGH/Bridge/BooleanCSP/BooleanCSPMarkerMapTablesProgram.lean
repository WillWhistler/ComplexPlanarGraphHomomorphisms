module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerControlProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidencePlanarInput

/-!
# Source-paid marker surgery on a numbered Boolean CSP incidence map

The public source contains the ordered incidence RawCode and the complete
numeric tables of its supplied planar rotation. The program derives the
marker control row from the RawCode itself and applies the capped
physical map-table fold. Its output is the scheduled enlarged map under
the exact base-table and planar-embedding certificates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPMarkerMapTablesProgram.N := natBitEncoding
open BooleanCSPMarkerMapTablesProgram
abbrev BooleanCSPMarkerMapTablesProgram.NL := listBitEncoding N
abbrev BooleanCSPMarkerMapTablesProgram.Rows := prodBitEncoding NL NL
abbrev BooleanCSPMarkerMapTablesProgram.Input := prodBitEncoding rawCodeBitEncoding Rows

/-- Read marker controls from ordered left incidence rows, then print
the complete rotation and pairing tables after every marker leaf. -/
noncomputable def rawCodeMarkerMapTablesProgram :
    Program (RawCode × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows := by
  let raw := projectFirst rawCodeBitEncoding Rows
  let tables := projectSecond rawCodeBitEncoding Rows
  let controls := rawCodeMarkerControlProgram.comp raw
  exact markerLeafNumericSourceProgram.comp
    (tables.fanout controls)

/-- The marker map tables program threads the leaf markers through the tables. -/
@[simp] theorem rawCodeMarkerMapTablesProgram_run
    (raw : RawCode) (tables : List ℕ × List ℕ) :
    rawCodeMarkerMapTablesProgram.run (raw, tables) =
      markerLeafNumericSourceProgram.run
        (tables, rawCodeMarkerControlProgram.run raw) := rfl

end SymPlGH.Bridge
