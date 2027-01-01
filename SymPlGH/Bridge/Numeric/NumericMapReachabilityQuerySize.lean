module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityQueryProgram
public import SymPlGH.Diagram.CodeRawBackedSize

/-!
# Source-size envelope for the supplied parity-cover query tables

Every entry of a complete numeric successor table is below its row
length. Thus the two parity-cover tables and both query indices have a
quadratic bit-size bound in the raw-backed shape size. This charges the
**size of the supplied query input** to the physical source. A standard
machine producing that input from the shape is a distinct obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Diagram

private abbrev N := natBitEncoding
private abbrev Row := listBitEncoding N
private abbrev Tables := prodBitEncoding Row Row
private abbrev ReachInput := prodBitEncoding Tables N
private abbrev QueryInput := prodBitEncoding ReachInput N

end SymPlGH.Bridge
