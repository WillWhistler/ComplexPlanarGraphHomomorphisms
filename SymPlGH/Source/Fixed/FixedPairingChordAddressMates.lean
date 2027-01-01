module

public import SymPlGH.Source.Fixed.FixedPairingChordAddress

/-!
# The original mate entries changed by an addressed switch

Returning from the cyclic cut changes the same four mates in the
original row. The effective mate column changes at the four
corresponding physical flags, including when an edge is a loop.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

namespace ChordSwitchAddress

variable {code : ShapeCode} (address : ChordSwitchAddress code) (pairing : FixedPortPairing code)

/-- Read a position in the original row. -/
abbrev originalPort := address.order address.site

/-- The physical flag at a position of the selected cut. -/
abbrev originalFlag (i : Fin (code.arity address.site)) := code.portFlag address.site (address.originalPort i)

variable (well : code.WellFormed)

end ChordSwitchAddress
end SymPlGH.Source
