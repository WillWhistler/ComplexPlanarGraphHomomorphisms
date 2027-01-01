module

public import SymPlGH.Source.Numeric.NumericChordSwitchTickProgram
public import SymPlGH.Source.Numeric.NumericChordSwitchTableSize

/-!
# Prefix size of the physical routing fold

The printed shape stays fixed. Its initial table pays for every
mate index, and the physical clock pays for the retained switch
count. These bounds hold at every prefix of the ordinary loop.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev N := natBitEncoding
abbrev NumericChordRoutingPrefixSize.U := unitBitEncoding
open NumericChordRoutingPrefixSize
abbrev NumericChordRoutingPrefixSize.Clock := listBitEncoding U
abbrev NumericChordRoutingPrefixSize.Tables := numericChordSwitchTablesBits

/-- The bit encoding of chord routing inputs: tables and a clock. -/
abbrev numericChordRoutingInputBits := prodBitEncoding Tables Clock

end SymPlGH.Source
