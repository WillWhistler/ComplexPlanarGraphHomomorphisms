module

public import SymPlGH.Source.Numeric.NumericSweptCurrentRetraction
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Write the addressed route through its selected physical gate

The addresses before the gate denote the internal transports.
The first-exit program scans the emitted row.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

private abbrev B := boolBitEncoding
private abbrev Addr := prodBitEncoding natBitEncoding natBitEncoding
private abbrev Contact := prodBitEncoding B Addr
private abbrev Contacts := listBitEncoding Contact
private abbrev Route := prodBitEncoding (listBitEncoding Addr) Addr

end SymPlGH.Source
