module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointFinite

/-!
# Physical endpoint readout without a tuple bound

The endpoint flag and vertex computations do not inspect the tuple
index. This form covers compact wire rows when the tuple list is empty.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev LN := listBitEncoding N
private abbrev Raw := finiteNetworkFlagRawInputEncoding
private abbrev Row := prodBitEncoding N LN
private abbrev LRow := listBitEncoding Row
private abbrev Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding) LRow
private abbrev NB := prodBitEncoding N B
private abbrev NBB := prodBitEncoding NB B
private abbrev Candidate := prodBitEncoding NBB N

end SymPlGH.Bridge
