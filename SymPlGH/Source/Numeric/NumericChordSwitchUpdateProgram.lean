module

public import SymPlGH.Source.Numeric.NumericChordSwitchCandidateProgram
public import SymPlGH.Source.Numeric.NumericChordSwitchOriginalEndpoints
public import SymPlGH.Source.Numeric.NumericChordSwitchPatchProgram

/-!
# Update both mate tables of one accepted switch

Patch the selected local mate row and the whole physical mate
column with the same two new chords. The Boolean check selects
both new tables together or returns the input tables together.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericChordSwitchUpdateProgram := natBitEncoding
abbrev NumericChordSwitchUpdateProgram.LN := listBitEncoding N_numericChordSwitchUpdateProgram
open NumericChordSwitchUpdateProgram
abbrev NumericChordSwitchUpdateProgram.LLN := listBitEncoding LN
private abbrev NN := prodBitEncoding N_numericChordSwitchUpdateProgram N_numericChordSwitchUpdateProgram
abbrev NumericChordSwitchUpdateProgram.Ends := numericChordEndpointsBits
abbrev NumericChordSwitchUpdateProgram.AddressBits := prodBitEncoding N_numericChordSwitchUpdateProgram Ends
abbrev NumericChordSwitchUpdateProgram.MapTables := prodBitEncoding LN LN
abbrev NumericChordSwitchUpdateProgram.RowsBits := prodBitEncoding LLN LLN
abbrev TablesBits := numericChordSwitchTablesBits
abbrev NumericChordSwitchUpdateProgram.RequestBits := numericChordSwitchRequestBits

/-- Install one supplied switch in both printed mate tables. -/
noncomputable def numericChordSwitchApplyProgram :
    Program (NumericChordSwitchTables × NumericChordSwitchIndex) NumericChordSwitchTables RequestBits TablesBits := by
  let tables := projectFirst TablesBits numericChordSwitchIndexBits
  let request := projectSecond TablesBits numericChordSwitchIndexBits
  let site := (projectFirst N_numericChordSwitchUpdateProgram AddressBits).comp request
  let address := (projectSecond N_numericChordSwitchUpdateProgram AddressBits).comp request
  let cut := (projectFirst N_numericChordSwitchUpdateProgram Ends).comp address
  let ends := (projectSecond N_numericChordSwitchUpdateProgram Ends).comp address
  let physical := (projectFirst numericCurveTablesBits RowsBits).comp tables
  let rows := (projectSecond numericCurveTablesBits RowsBits).comp tables
  let portRows := (projectFirst LLN LLN).comp rows
  let mateRows := (projectSecond LLN LLN).comp rows
  let port := (selectFramedListGetD LN []).comp (site.fanout portRows)
  let mate := (selectFramedListGetD LN []).comp (site.fanout mateRows)
  let width := (lengthFramedList N_numericChordSwitchUpdateProgram).comp port
  let original := numericOriginalChordEndpointsProgram.comp ((width.fanout cut).fanout ends)
  let flags := numericPhysicalChordEndpointsProgram.comp (port.fanout original)
  let newMate := numericChordSwitchPatchProgram.comp (mate.fanout original)
  let newMateRows := (setFramedList LN).comp ((site.fanout newMate).fanout mateRows)
  let transitions := (projectFirst MapTables LN).comp physical
  let boundary := (projectSecond MapTables LN).comp physical
  let oldEffective := (projectFirst LN LN).comp transitions
  let edgeMate := (projectSecond LN LN).comp transitions
  let newEffective := numericChordSwitchPatchProgram.comp (oldEffective.fanout flags)
  let newPhysical := (newEffective.fanout edgeMate).fanout boundary
  exact newPhysical.fanout (portRows.fanout newMateRows)

/-- Verify one address and take the corresponding pair of mate tables. -/
noncomputable def numericChordSwitchUpdateProgram :
    Program (NumericChordSwitchTables × NumericChordSwitchIndex) NumericChordSwitchTables RequestBits TablesBits :=
  (selectByBool TablesBits).comp
    (numericChordSwitchCandidateProgram.fanout
      (numericChordSwitchApplyProgram.fanout (projectFirst TablesBits numericChordSwitchIndexBits)))

/-- The update applies the switch when it is a candidate and keeps the tables otherwise. -/
@[simp] theorem numericChordSwitchUpdateProgram_run
    (tables : NumericChordSwitchTables) (address : NumericChordSwitchIndex) :
    numericChordSwitchUpdateProgram.run (tables,address) =
      if numericChordSwitchCandidateProgram.run (tables,address) then
        numericChordSwitchApplyProgram.run (tables,address) else tables := by
  simp [numericChordSwitchUpdateProgram]

end SymPlGH.Source
