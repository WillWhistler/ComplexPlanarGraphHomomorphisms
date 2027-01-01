module

public import SymPlGH.Source.Numeric.NumericChordSwitchRosterProgram
public import SymPlGH.Source.Numeric.NumericChordSwitchScanProgram

/-!
# Perform one complete addressed switch search

The roster uses the selected mate rows in their printed order.
The scan has the same first accepted address as the finite
selector and applies that address to both mate views.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev NumericChordSwitchRoundProgram.N := natBitEncoding
open NumericChordSwitchRoundProgram
abbrev NumericChordSwitchRoundProgram.LN := listBitEncoding N
abbrev NumericChordSwitchRoundProgram.LLN := listBitEncoding LN
abbrev NumericChordSwitchRoundProgram.Tables := numericChordSwitchTablesBits

/-- Generate the complete bounded roster and take one checked switch. -/
noncomputable def numericChordSwitchRoundProgram :
    Program NumericChordSwitchTables (Option NumericChordSwitchIndex × NumericChordSwitchTables)
      Tables numericChordSwitchScanOutputBits := by
  let rows := projectSecond numericCurveTablesBits (prodBitEncoding LLN LLN)
  let mates := (projectSecond LLN LLN).comp rows
  let roster := numericChordSwitchRosterProgram.comp mates
  exact numericChordSwitchScanProgram.comp ((Program.identity Tables).fanout roster)

end SymPlGH.Source
