module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyIncidencePrinter
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalBaseIncidencePrinter
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical variable rows from an encoded incidence map

A numbered bipartite `RawCode` carries every vertex's cyclic port row.
For a planar counting CSP, its right rows must match the ordered
constraint scopes. The programs here extract the left rows and print
the physical numeric CSP/rotation word. Their input includes the
complete incidence code, so no embedding is synthesized from scopes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

abbrev N_booleanCSPRawIncidencePhysicalRowsPrinter := natBitEncoding
abbrev BooleanCSPRawIncidencePhysicalRowsPrinter.LN := listBitEncoding N_booleanCSPRawIncidencePhysicalRowsPrinter
open BooleanCSPRawIncidencePhysicalRowsPrinter
abbrev BooleanCSPRawIncidencePhysicalRowsPrinter.LNN := listBitEncoding LN
abbrev BooleanCSPRawIncidencePhysicalRowsPrinter.RawInput :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- Extract the cyclic occurrence-ID row at each variable from the
physically encoded left side of a numbered incidence code. -/
noncomputable def rawIncidenceVariableRowsProgram :
    Program RawCode (List (List ℕ)) rawCodeBitEncoding LNN :=
  (mapFramedList (projectSecond N_booleanCSPRawIncidencePhysicalRowsPrinter LN)).comp
    rawCodeLeftFlatRowsProgram

/-- The variable rows program lists the left rows of a raw code. -/
@[simp] theorem rawIncidenceVariableRowsProgram_run (raw : RawCode) :
    rawIncidenceVariableRowsProgram.run raw =
      raw.left.map (fun row => row.ports.map Fin.val) := by
  change (raw.left.map flattenRow).map Prod.snd = _
  simp [List.map_map, flattenRow]

/-- Print the physical CSP source word from the encoded numeric CSP
and the encoded full incidence code. The complete input, including the
rotation witness, is charged to the standard TM2 machine. -/
noncomputable def rawIncidenceCSPPhysicalWordProgram :
    Program (RawInstance × RawCode)
      PhysicalBooleanCSPBaseIncidence RawInput
      physicalBooleanCSPBaseIncidenceBitEncoding :=
  (projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding).fanout
    (rawIncidenceVariableRowsProgram.comp
      (projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding))

/-- The physical word program prints the CSP together with the numeric left rows of the incidence
    code. -/
@[simp] theorem rawIncidenceCSPPhysicalWordProgram_run
    (code : RawInstance) (raw : RawCode) :
    rawIncidenceCSPPhysicalWordProgram.run (code, raw) =
      (code, raw.left.map (fun row => row.ports.map Fin.val)) := by
  simp [rawIncidenceCSPPhysicalWordProgram]

end SymPlGH.Bridge
