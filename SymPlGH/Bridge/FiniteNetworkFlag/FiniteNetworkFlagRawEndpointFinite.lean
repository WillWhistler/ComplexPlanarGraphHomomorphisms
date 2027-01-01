module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleFilterProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagDenseTriangle
/-!
# Typed readouts of the physical endpoint clients

The checked closed shape supplies the exact finite flag and ordered
vertex coordinate named by each in-range candidate. Tuple labels
are read only for admissible triangles at that endpoint.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {input : FiniteNetworkFlagRawInput}

private abbrev Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding)
    (listBitEncoding (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)))
private abbrev Candidate := prodBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)
    boolBitEncoding) natBitEncoding

end SymPlGH.Bridge
