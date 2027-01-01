module

public import SymPlGH.Source.Fixed.FixedPairingChordSwitchPartition
public import SymPlGH.Source.Fixed.FixedPairingCurveEffectiveRoots
public import SymPlGH.Source.FinitePairing

/-!
# The closed-curve measure for local routing

A switch merging a closed curve with another curve strictly
decreases the number of closed components. The least flag of
a curve is also the lower endpoint of one actual physical
edge, giving the initial edge-count bound.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open scoped Classical

variable {code : ShapeCode} (well : code.WellFormed)

variable (pairing : FixedPortPairing code) (vertex : Fin code.vertexCount)
  {a b c d : Fin (code.arity vertex)}
  (ab : pairing.mate vertex a = b) (cd : pairing.mate vertex c = d)
  (hab : a < b) (hbc : b < c) (hcd : c < d)

local notation "fresh" => pairing.switchChords vertex ab cd hab hbc hcd
local notation "flag" => code.portFlag vertex

end SymPlGH.Source
