module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupNonAffinePinsProgram
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawFormula

/-!
# Physical port pins and official edge labels

The raw closed-shape port table uses the official bipartite edge rank
`2 * edge + shore`. Dividing the flag number by two recovers the wire
label position, including for parallel edges and repeated port
references. The physical port order is the reversed order fixed by
the closed-shape construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open FiniteNetworkPalettePairTriangleMap

/-- Total numeric lookup of the official wire index at a physical
occurrence port. Malformed occurrence or port indices return `none`. -/
def officialPortWireIndex? (code : RawCode)
    (vertex port : ℕ) : Option ℕ :=
  (((closedRawShape code).portFlag[vertex]?).bind
    (fun ports => ports[port]?)).map (· / 2)

end SymPlGH.Bridge
