module

public import SymPlGH.Source.Fixed.FixedPairingChordSwitchConnectivity

/-!
# Components away from a switched pair of chords

Only through moves from the four selected flags change. A
walk on a component disjoint from those flags transfers to the
other pairing with the same physical endpoints.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram SymPlGH.Source.MarkedCurve
open scoped Classical

variable {code : ShapeCode} (well : code.WellFormed)

variable (pairing : FixedPortPairing code) (vertex : Fin code.vertexCount)
  {a b c d : Fin (code.arity vertex)}
  (ab : pairing.mate vertex a = b) (cd : pairing.mate vertex c = d)
  (hab : a < b) (hbc : b < c) (hcd : c < d)

local notation "fresh" => pairing.switchChords vertex ab cd hab hbc hcd
local notation "flag" => code.portFlag vertex

end SymPlGH.Source
